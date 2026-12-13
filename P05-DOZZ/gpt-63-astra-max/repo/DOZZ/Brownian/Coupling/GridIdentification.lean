/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Brownian.Barrier.FirstHitFiniteDensity
public import DOZZ.Brownian.Coupling.Interpolation

@[expose] public noncomputable section

namespace DOZZ.Proofs

open Filter MeasureTheory _root_.ProbabilityTheory _root_.Set TopologicalSpace Topology
open scoped Classical _root_.ENNReal _root_.NNReal

/-!
# Deterministic Markov law of the actual three-dimensional Wiener source

Apply the proved scalar stopped-past/full-future product law to the three independent coordinate
paths, then interchange the finite product and the past/future pair. This retains all radial past
tests and the actual independent Euclidean Gaussian increment.

Positive current times avoid the singular radial start; the Maxwell entrance law supplies that start.
-/

/-- Stop and hold all three actual coordinate paths at one deterministic time. -/
def wienerTripleStop (s : ℝ≥0) (V : BrownianTriple) : BrownianTriple :=
  fun i => stopBrownianPath (V i) s

/-- Restart all three actual coordinate paths with zero future increments. -/
def wienerTripleShift (s : ℝ≥0) (V : BrownianTriple) : BrownianTriple :=
  fun i => brownianShiftPath s (V i)

theorem measurable_wienerTripleStop (s : ℝ≥0) : Measurable (wienerTripleStop s) := by
  apply measurable_pi_iff.mpr
  intro i
  exact continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))

/-- The actual stopped past and full future of the Wiener triple have product law. -/
theorem wienerTriple_deterministic_restart_joint_map (s : ℝ≥0) :
    wienerTripleMeasure.map (fun V => (wienerTripleStop s V, wienerTripleShift s V)) =
      (wienerTripleMeasure.map (wienerTripleStop s)).prod wienerTripleMeasure := by
  let Q := wienerPathMeasure.map (fun p => stopBrownianPath p s)
  have hscalar : wienerPathMeasure.map (fun p => (stopBrownianPath p s, brownianShiftPath s p)) =
      Q.prod wienerPathMeasure :=
    brownianPath_deterministic_restart_joint_map wienerPathMeasure wienerPathMeasure_isBrownian
      s (fun p => stopBrownianPath p s) (measurable_stopBrownianPath_raw s)
  have hQprob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr inferInstance
  let _ := hQprob
  let e := MeasurableEquiv.arrowProdEquivProdArrow BrownianPath BrownianPath (Fin 3)
  let pairs := fun V : BrownianTriple => fun i : Fin 3 => (stopBrownianPath (V i) s, brownianShiftPath s (V i))
  have hpairs : Measurable pairs := measurable_pi_iff.mpr fun i =>
    (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))).prodMk
      (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i)))
  trans (wienerTripleMeasure.map pairs).map e
  · rw [Measure.map_map e.measurable hpairs]
    rfl
  trans (Measure.pi (fun _ => Q.prod wienerPathMeasure)).map e
  · change ((Measure.pi (fun _ : Fin 3 => wienerPathMeasure)).map
      (fun V i => (stopBrownianPath (V i) s, brownianShiftPath s (V i)))).map e = _
    rw [Measure.pi_map_pi (f := fun (_ : Fin 3) (p : BrownianPath) =>
      (stopBrownianPath p s, brownianShiftPath s p)) (fun _ =>
      ((continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).prodMk
        (continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk measurable_id))).aemeasurable)]
    simp_rw [hscalar]
  rw [(measurePreserving_arrowProdEquivProdArrow BrownianPath BrownianPath (Fin 3)
    (fun _ => Q) (fun _ => wienerPathMeasure)).map_eq, show wienerTripleMeasure.map (wienerTripleStop s) = Measure.pi (fun _ => Q) by
    exact Measure.pi_map_pi (fun _ =>
      (continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)).aemeasurable)]; rfl

/-- Every jointly measurable stopped-past/full-future test has the actual independent product integral. -/
theorem wienerTriple_deterministic_restart_lintegral (s : ℝ≥0)
    (F : BrownianTriple × BrownianTriple → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ V, F (wienerTripleStop s V, wienerTripleShift s V) ∂wienerTripleMeasure) =
      ∫⁻ V, ∫⁻ U, F (wienerTripleStop s V, U) ∂wienerTripleMeasure ∂wienerTripleMeasure := by
  rw [← lintegral_map hF ((measurable_wienerTripleStop s).prodMk (by
      apply measurable_pi_iff.mpr
      intro i
      exact continuous_brownianShiftPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i)))),
    wienerTriple_deterministic_restart_joint_map s, lintegral_prod _ hF.aemeasurable,
    lintegral_map (show Measurable (fun x => ∫⁻ y, F (x, y) ∂wienerTripleMeasure) from
      Measurable.lintegral_prod_right (show Measurable (Function.uncurry (fun x y => F (x, y))) from hF))
      (measurable_wienerTripleStop s)]

/-- Centered vector evaluation of the actual coordinate paths. -/
def wienerVectorEval (t : ℝ≥0) (V : BrownianTriple) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => V i t)

theorem measurable_wienerVectorEval (t : ℝ≥0) : Measurable (wienerVectorEval t) :=
  (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- Stopping retains the actual vector value at the stopping time. -/
theorem wienerVectorEval_stop (s : ℝ≥0) (V : BrownianTriple) :
    wienerVectorEval s (wienerTripleStop s V) = wienerVectorEval s V := by
  apply WithLp.ofLp_injective 2
  funext i
  change V i _ = V i s
  simp

/-- The actual shifted path reconstructs every future vector value from its start and increment. -/
theorem wienerVectorEval_shift_add (s dt : ℝ≥0) (V : BrownianTriple) :
    wienerVectorEval s V + wienerVectorEval dt (wienerTripleShift s V) = wienerVectorEval (s + dt) V := by
  apply WithLp.ofLp_injective
  funext i
  change V i s + (V i _ - V i s) = V i _
  ring

/-- The Wiener vector has the actual centered Euclidean Gaussian evaluation law. -/
theorem wienerVectorEval_hasLaw (t : ℝ≥0) :
    HasLaw (wienerVectorEval t) (radialGaussianVectorMeasure t) wienerTripleMeasure :=
  by
  /- Actual vector evaluations have the same centered Gaussian law as the increment kernel. -/
  have hmap : HasLaw (WithLp.toLp 2)
      (radialGaussianVectorMeasure t) (Measure.pi (fun _ => gaussianReal 0 t)) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable.aemeasurable, rfl⟩
  exact hmap.comp (wienerTriple_eval_hasLaw t)

/-- Deterministic-time vector Markov identity retains arbitrary measurable tests of the entire stopped past. -/
theorem wienerVector_deterministic_markov_lintegral (s dt : ℝ≥0)
    (G : BrownianTriple × EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ V, G (wienerTripleStop s V, wienerVectorEval (s + dt) V) ∂wienerTripleMeasure) =
      ∫⁻ V, ∫⁻ w, G (wienerTripleStop s V, wienerVectorEval s V + w)
        ∂radialGaussianVectorMeasure dt ∂wienerTripleMeasure := by
  let F := fun p : BrownianTriple × BrownianTriple =>
    G (p.1, wienerVectorEval s p.1 + wienerVectorEval dt p.2)
  have h := wienerTriple_deterministic_restart_lintegral s F (hG.comp (measurable_fst.prodMk
    (((measurable_wienerVectorEval s).comp measurable_fst).add
      ((measurable_wienerVectorEval dt).comp measurable_snd))))
  simp only [F, wienerVectorEval_stop, wienerVectorEval_shift_add] at h
  rw [h]
  apply lintegral_congr
  intro V
  rw [← (wienerVectorEval_hasLaw dt).map_eq,
    lintegral_map (show Measurable (fun w => G (wienerTripleStop s V, wienerVectorEval s V + w)) from
      hG.comp (measurable_const.prodMk (measurable_const.add measurable_id)))
      (measurable_wienerVectorEval dt)]

/-- A positive-time Gaussian vector is nonzero almost surely under the actual Wiener source. -/
theorem wienerVectorEval_ne_zero_ae (s : ℝ≥0) (hs : 0 < s) :
    ∀ᵐ V ∂wienerTripleMeasure, wienerVectorEval s V ≠ 0 := by
  /- The centered vector law is exactly the Euclidean heat-density measure. -/
  have radialGaussianVectorMeasure_eq_withDensity :
      radialGaussianVectorMeasure s = volume.withDensity
        (radialGaussianVectorDensity s) := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_radialGaussianVectorMeasure s hs f hf,
      lintegral_withDensity_eq_lintegral_mul volume (measurable_radialGaussianVectorDensity s) hf]
    rfl
  apply (ae_map_iff (measurable_wienerVectorEval s).aemeasurable
    (measurableSet_singleton 0).compl).mp
  simp only [(wienerVectorEval_hasLaw s).map_eq, ae_iff, not_not, mem_singleton_iff]
  exact radialGaussianVectorMeasure_eq_withDensity ▸ withDensity_absolutelyContinuous _ _ (measure_singleton _)

/-- Radial deterministic-time Markov identity with arbitrary measurable tests of the entire stopped past. -/
theorem wienerRadial_deterministic_markov_lintegral (s : ℝ≥0) (hs : 0 < s)
    (dt : ℝ≥0) (ht : 0 < dt) (G : BrownianTriple × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ V, G (wienerTripleStop s V, ‖wienerVectorEval (s + dt) V‖) ∂wienerTripleMeasure) =
      ∫⁻ V, ∫⁻ y, G (wienerTripleStop s V, y) *
        ENNReal.ofReal (conditionedPositiveTransitionDensity 0 dt ‖wienerVectorEval s V‖ y)
          ∂volume ∂wienerTripleMeasure := by
  have hGnorm : Measurable (fun p : BrownianTriple × EuclideanSpace ℝ (Fin 3) => G (p.1, ‖p.2‖)) :=
    hG.comp (measurable_fst.prodMk measurable_snd.norm)
  rw [wienerVector_deterministic_markov_lintegral s dt _ hGnorm]
  apply lintegral_congr_ae
  filter_upwards [wienerVectorEval_ne_zero_ae s hs] with V hV
  exact lintegral_radialGaussian_transition _ hV dt ht
    _ (hG.comp (measurable_const.prodMk measurable_id))

/-- Finite radial observations of the actual Wiener triple. -/
def wienerRadialSamples {n : ℕ} (times : Fin n → ℝ≥0) (V : BrownianTriple) : Fin n → ℝ :=
  fun i => ‖wienerVectorEval (times i) V‖

/-- Actual radial skeleton observations are measurable on the original source space. -/
theorem measurable_wienerRadialSamples {n : ℕ} (times : Fin n → ℝ≥0) :
    Measurable (wienerRadialSamples times) :=
  measurable_pi_iff.mpr fun i => (measurable_wienerVectorEval (times i)).norm

/-- Every observation before a stop is retained exactly in the stopped coordinate paths. -/
theorem wienerVectorEval_stop_of_le (s t : ℝ≥0) (ht : t ≤ s) (V : BrownianTriple) :
    wienerVectorEval t (wienerTripleStop s V) = wienerVectorEval t V := by
  apply WithLp.ofLp_injective 2
  funext i
  change V i _ = V i t
  rw [min_eq_left ht]

/-- Finite radial histories before a deterministic time are unchanged by stopping. -/
theorem wienerRadialSamples_stop {n : ℕ} (times : Fin n → ℝ≥0) (s : ℝ≥0)
    (ht : ∀ i, times i ≤ s) (V : BrownianTriple) :
    wienerRadialSamples times (wienerTripleStop s V) = wienerRadialSamples times V := by
  funext i
  exact congrArg norm (wienerVectorEval_stop_of_le s _ (ht i) V)

/-- Initial radial value has the exact Maxwell entrance measure. -/
theorem wienerRadialEval_map (t : ℝ≥0) (ht : 0 < t) :
    wienerTripleMeasure.map (‖wienerVectorEval t ·‖) = conditionedPositiveEntranceMeasure 0 t := by
  /- The raw independent Gaussian coordinates already realize the entrance law. -/
  have h :
      HasLaw (‖rogersPitmanVectorAt 0 · t‖)
        (conditionedPositiveEntranceMeasure 0 t) wienerTripleMeasure := by
    have hmap : HasLaw (‖WithLp.toLp 2 ·‖)
        (conditionedPositiveEntranceMeasure 0 t)
        (Measure.pi (fun i : Fin 3 => gaussianReal (if i = 0 then 0 * t else 0) t)) :=
      ⟨(PiLp.continuous_toLp 2 _).norm.measurable.aemeasurable,
        three_gaussian_norm_map_eq_entrance 0 (le_refl 0) t ht⟩
    exact hmap.comp (wienerTriple_drifted_eval_hasLaw 0 t)
  conv at h => arg 1; equals (‖wienerVectorEval t ·‖) =>
    funext V
    congr 1
    apply WithLp.ofLp_injective 2
    funext i
    simp [rogersPitmanVectorAt, wienerVectorEval]
  exact h.map_eq

/-!
# Exact finite radial skeleton densities

Factor the literal positive finite-dimensional density at its final observation. Lebesgue measure
is transported by the explicit last-coordinate split, so every induction step retains all state and
time operands of the transition density.
-/

/-- Split a finite real vector into its initial block and final coordinate. -/
def radialSkeletonLastSplit (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
    (MeasurableEquiv.prodComm : ℝ × (Fin n → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ))

/-- Splitting the last coordinate preserves literal Lebesgue volume. -/
theorem radialSkeletonLastSplit_measurePreserving (n : ℕ) :
    MeasurePreserving (radialSkeletonLastSplit n) := by
  exact (id Measure.measurePreserving_swap).comp (volume_preserving_piFinSuccAbove _ _)

/-- Its initial block is the actual `Fin.init`, without reordering observations. -/
theorem radialSkeletonLastSplit_fst (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (radialSkeletonLastSplit n x).1 = Fin.init x := by
  funext i
  simp [radialSkeletonLastSplit]
  rfl

/-- Its final coordinate is the actual last observation. -/
theorem radialSkeletonLastSplit_snd (n : ℕ) (x : Fin (n + 1) → ℝ) :
    (radialSkeletonLastSplit n x).2 = x (Fin.last n) := rfl

/-- The literal finite-dimensional density measure in positive coordinates. -/
def radialSkeletonDensityMeasure (a : ℝ) {n : ℕ} (times : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (conditionedPositiveFDDVectorDensity a times)

/-- Last-coordinate factorization of the positive density before applying `ofReal`. -/
theorem conditionedPositiveFDDDensity_last_split (a : ℝ) (n : ℕ)
    (times x : Fin (n + 2) → ℝ) :
    conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) =
      conditionedPositiveFDDDensity a (List.ofFn (Fin.init times)) (List.ofFn (Fin.init x)) *
        conditionedPositiveTransitionDensity a (times (Fin.last (n + 1)) - times (Fin.last n).castSucc)
          (x (Fin.last n).castSucc) (x (Fin.last (n + 1))) := by
  rw [List.ofFn_succ', List.ofFn_succ' x]
  simp only [List.concat_eq_append]
  change conditionedPositiveFDDDensity a ((List.ofFn (Fin.init times)) ++ [times (Fin.last (n + 1))])
    ((List.ofFn (Fin.init x)) ++ [x (Fin.last (n + 1))]) = _
  rw [List.ofFn_succ, List.ofFn_succ, List.cons_append, List.cons_append,
    conditionedPositiveFDDDensity_append_split a _ _ _ _ _ _ (by simp),
    conditionedPositiveLastTime_ofFn_tail, conditionedPositiveLastState_ofFn_tail]
  simp only [conditionedPositiveTimeChainDensity, mul_one]
  rfl

/-- Last-coordinate factorization retains the `max 0` convention exactly. -/
theorem conditionedPositiveFDDVectorDensity_last_split (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (times x : Fin (n + 2) → ℝ) :
    conditionedPositiveFDDVectorDensity a times x =
      conditionedPositiveFDDVectorDensity a (Fin.init times) (Fin.init x) *
        ENNReal.ofReal (conditionedPositiveTransitionDensity a
          (times (Fin.last (n + 1)) - times ((Fin.last n).castSucc))
          (x ((Fin.last n).castSucc)) (x (Fin.last (n + 1)))) := by
  have hpast := conditionedPositiveFDDDensity_nonneg ha
    (List.ofFn (Fin.init times)) (List.ofFn (Fin.init x)) (by simp)
  rw [conditionedPositiveFDDVectorDensity,
    max_eq_right (conditionedPositiveFDDDensity_nonneg ha _ _ (by simp)),
    conditionedPositiveFDDDensity_last_split, ENNReal.ofReal_mul hpast,
    conditionedPositiveFDDVectorDensity, max_eq_right hpast]

/-- Nonnegative transition-density kernel, with zero fibers at nonpositive starts. -/
def radialSkeletonTransitionDensityKernel (a dt : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (volume : Measure ℝ)).withDensity
    (fun x y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt x y))

instance isSFiniteKernel_radialSkeletonTransitionDensityKernel (a dt : ℝ) :
    IsSFiniteKernel (radialSkeletonTransitionDensityKernel a dt) := by
  apply Kernel.IsSFiniteKernel.withDensity
  intro x y
  exact ENNReal.ofReal_ne_top

/-- Every density-kernel fiber is the literal Doob transition-density measure. -/
theorem radialSkeletonTransitionDensityKernel_apply (a dt x : ℝ) :
    radialSkeletonTransitionDensityKernel a dt x = conditionedPositiveTransitionMeasure a dt x := by
  rw [radialSkeletonTransitionDensityKernel, Kernel.withDensity_apply _
    (measurable_conditionedPositiveTransitionDensity_pair a dt).ennreal_ofReal, Kernel.const_apply]
  rfl

/-- Integrating against a fiber preserves the explicit nonnegative transition density. -/
theorem radialSkeletonTransitionDensityKernel_lintegral (a dt x : ℝ) (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y, F y ∂radialSkeletonTransitionDensityKernel a dt x) =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity a dt x y) := by
  rw [radialSkeletonTransitionDensityKernel_apply, conditionedPositiveTransitionMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable (fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt x y)) from
        ((measurable_conditionedPositiveTransitionDensity_pair a dt).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal) hF]
  apply lintegral_congr
  intro y
  exact mul_comm _ _

/-- Transporting a literal FDD through the last split gives the explicit product-density measure. -/
theorem radialSkeletonDensityMeasure_last_split (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (times : Fin (n + 2) → ℝ) :
    (radialSkeletonDensityMeasure a times).map (radialSkeletonLastSplit (n + 1)) =
      (volume : Measure ((Fin (n + 1) → ℝ) × ℝ)).withDensity (fun p =>
        conditionedPositiveFDDVectorDensity a (Fin.init times) p.1 *
          ENNReal.ofReal (conditionedPositiveTransitionDensity a
            (times (Fin.last (n + 1)) - times ((Fin.last n).castSucc)) (p.1 (Fin.last n)) p.2)) := by
  rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv
    (radialSkeletonLastSplit (n + 1)) volume volume (radialSkeletonLastSplit_measurePreserving _)
      _ (measurable_conditionedPositiveFDDVectorDensity a times)]
  apply withDensity_congr_ae
  filter_upwards [] with p
  rw [Function.comp_apply, conditionedPositiveFDDVectorDensity_last_split a ha n]
  have hf := radialSkeletonLastSplit_fst (n + 1) ((radialSkeletonLastSplit (n + 1)).symm p)
  have hs := radialSkeletonLastSplit_snd (n + 1) ((radialSkeletonLastSplit (n + 1)).symm p)
  rw [MeasurableEquiv.apply_symm_apply] at hf hs
  have hv := congrFun hf (Fin.last n)
  unfold Fin.init at hv
  rw [← hf, ← hs, ← hv]

/-- The final FDD factor is an actual composition-product with the literal transition-density kernel. -/
theorem radialSkeletonDensityMeasure_last_compProd (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (times : Fin (n + 2) → ℝ) :
    (radialSkeletonDensityMeasure a times).map (radialSkeletonLastSplit (n + 1)) =
      (radialSkeletonDensityMeasure a (Fin.init times)) ⊗ₘ
        (radialSkeletonTransitionDensityKernel a
          (times (Fin.last (n + 1)) - times ((Fin.last n).castSucc))).comap
            (fun x : Fin (n + 1) → ℝ => x (Fin.last n)) (measurable_pi_apply _) := by
  rw [radialSkeletonDensityMeasure_last_split a ha n times]
  let dt := times (Fin.last _) - times (Fin.last n).castSucc
  have hm : Measurable (Function.uncurry (fun (x : Fin (n + 1) → ℝ) y =>
      ENNReal.ofReal (conditionedPositiveTransitionDensity a dt (x (Fin.last n)) y))) := by
    have hp : Measurable (fun p : (Fin (n + 1) → ℝ) × ℝ => (p.1 (Fin.last n), p.2)) :=
      ((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd
    exact ((measurable_conditionedPositiveTransitionDensity_pair a dt).comp hp).ennreal_ofReal
  rw [show (radialSkeletonTransitionDensityKernel a dt).comap
    (· (Fin.last n)) (measurable_pi_apply _) =
    (Kernel.const (Fin (n + 1) → ℝ) (volume : Measure ℝ)).withDensity
      (fun x y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt (x (Fin.last n)) y)) by
    ext x S hS
    rw [Kernel.comap_apply, radialSkeletonTransitionDensityKernel_apply, Kernel.withDensity_apply _ hm,
      Kernel.const_apply]
    rfl,
    radialSkeletonDensityMeasure]
  have hf : IsSFiniteKernel ((Kernel.const (Fin (n + 1) → ℝ) (volume : Measure ℝ)).withDensity
      (fun x y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt (x (Fin.last n)) y))) := by
    apply Kernel.IsSFiniteKernel.withDensity
    intro x y
    exact ENNReal.ofReal_ne_top
  let _ := hf
  rw [Measure.withDensity_compProd_withDensity
    (measurable_conditionedPositiveFDDVectorDensity a _) hm,
    Measure.compProd_const, ← Measure.volume_eq_prod]

/-- The actual radial history has the same last-step density-kernel factorization. -/
theorem wienerRadial_samples_next_density_joint_map {n : ℕ} (times : Fin (n + 1) → ℝ≥0)
    (s : ℝ≥0) (hs : 0 < s) (htimes : ∀ i, times i ≤ s)
    (hlast : times (Fin.last n) = s) (dt : ℝ≥0) (ht : 0 < dt) :
    wienerTripleMeasure.map (fun V => (wienerRadialSamples times V, ‖wienerVectorEval (s + dt) V‖)) =
      (wienerTripleMeasure.map (wienerRadialSamples times)) ⊗ₘ
        (radialSkeletonTransitionDensityKernel 0 dt).comap
          (· (Fin.last n)) (measurable_pi_apply _) := by
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF ((measurable_wienerRadialSamples times).prodMk (measurable_wienerVectorEval (s + dt)).norm),
    show (∫⁻ V, F (wienerRadialSamples times V, ‖wienerVectorEval (s + dt) V‖) ∂wienerTripleMeasure) =
        ∫⁻ V, ∫⁻ y, F (wienerRadialSamples times V, y) *
          ENNReal.ofReal (conditionedPositiveTransitionDensity 0 dt ‖wienerVectorEval s V‖ y)
            ∂volume ∂wienerTripleMeasure by
        simpa [wienerRadialSamples_stop times s htimes] using wienerRadial_deterministic_markov_lintegral s hs dt ht _ (hF.comp (((measurable_wienerRadialSamples times).comp measurable_fst).prodMk measurable_snd)),
    Measure.lintegral_compProd hF,
    lintegral_map hF.lintegral_kernel_prod_right' (measurable_wienerRadialSamples times)]
  apply lintegral_congr
  intro V
  rw [Kernel.comap_apply, radialSkeletonTransitionDensityKernel_lintegral _ _ _ _
    (show Measurable (fun y => F (wienerRadialSamples times V, y)) from
      hF.comp (measurable_const.prodMk measurable_id))]
  simp [wienerRadialSamples, hlast]

/-- A one-coordinate FDD is exactly the literal entrance measure. -/
theorem radialSkeletonDensityMeasure_one_map (a : ℝ) (ha : 0 ≤ a) (times : Fin 1 → ℝ)
    (ht : 0 < times 0) :
    (radialSkeletonDensityMeasure a times).map (MeasurableEquiv.funUnique (Fin 1) ℝ) =
      conditionedPositiveEntranceMeasure a (times 0) := by
  rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv
    (MeasurableEquiv.funUnique _ ℝ) volume volume (volume_preserving_funUnique (Fin 1) ℝ)
      _ (measurable_conditionedPositiveFDDVectorDensity a times), conditionedPositiveEntranceMeasure]
  apply withDensity_congr_ae
  filter_upwards [] with y
  have hn := conditionedPositiveEntranceDensity_nonneg ha ht y
  change ENNReal.ofReal _ = _
  simp [List.ofFn_succ, List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity, mul_one]

/-- The actual Wiener radial skeleton has the full exact zero-drift FDD density. -/
theorem wienerRadialSamples_zeroDrift_fdd : ∀ (n : ℕ) (times : Fin (n + 1) → ℝ≥0),
    (∀ i, 0 < times i) → StrictMono times →
    wienerTripleMeasure.map (wienerRadialSamples times) =
      radialSkeletonDensityMeasure 0 (fun i => (times i : ℝ)) := by
  intro n
  induction n with
  | zero =>
    intro times hpos hmono
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable (measurable_wienerRadialSamples times),
      radialSkeletonDensityMeasure_one_map 0 (le_refl 0) _ (hpos 0)]
    exact wienerRadialEval_map _ (hpos 0)
  | succ n ih =>
    intro times hpos hmono
    let past := Fin.init times
    let s := times (Fin.last n).castSucc
    let dt := times (Fin.last _) - s
    have hlastlt : s < times (Fin.last _) := hmono (Fin.castSucc_lt_last _)
    let e := radialSkeletonLastSplit (n + 1)
    apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable (measurable_wienerRadialSamples times)]
    unfold Function.comp
    conv_lhs => arg 1; equals (fun V => (wienerRadialSamples past V, ‖wienerVectorEval (s + dt) V‖)) =>
      funext V
      apply Prod.ext
      · rw [radialSkeletonLastSplit_fst]
        rfl
      · rw [radialSkeletonLastSplit_snd, add_tsub_cancel_of_le hlastlt.le]
        rfl
    rw [wienerRadial_samples_next_density_joint_map past s (hpos _) (fun i => hmono.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))) rfl dt (tsub_pos_iff_lt.mpr hlastlt),
      ih past (fun i => hpos i.castSucc) (hmono.comp Fin.strictMono_castSucc), radialSkeletonDensityMeasure_last_compProd 0 (le_refl 0) n]
    rw [NNReal.coe_sub hlastlt.le]
    rfl

/-- Reflection of the literal positive FDD measure is the literal negative FDD measure. -/
theorem radialSkeletonDensityMeasure_map_neg (a : ℝ) {n : ℕ} (times : Fin n → ℝ) :
    (radialSkeletonDensityMeasure a times).map (conditionedCoordinateNegEquiv (Fin n)) =
      (volume : Measure (Fin n → ℝ)).withDensity (fun x => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity a (List.ofFn times) (List.ofFn x)))) := by
  let e := conditionedCoordinateNegEquiv (Fin n)
  rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv e volume volume ⟨e.measurable, map_conditionedCoordinateNegEquiv_volume (Fin n)⟩
    _ (measurable_conditionedPositiveFDDVectorDensity a times)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  change ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity a (List.ofFn times)
    (List.ofFn fun i => -x i))) = _
  have h := negativeConditionedFDDDensity_reflect a (List.ofFn times) (List.ofFn fun i => -x i)
  simp only [List.map_ofFn, Function.comp_def, neg_neg] at h
  rw [← h]

/-!
# Radial endpoint profiles for entire finite histories

Symmetry of the Cartesian heat density and the actual vector Markov law show that multiplying
by any finite family of radial observation tests leaves a radial density at the final vector.

The cylindrical identity can therefore average the terminal Gaussian tilt while retaining all
previous observations.
-/

/-- Radial heat propagation with an arbitrary Cartesian terminal test, in adjoint form. -/
theorem lintegral_radial_profile_heat (t : ℝ≥0) (ht : 0 < t)
    (u f : ℝ → ℝ≥0∞) (hu : Measurable u) (hf : Measurable f)
    (H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ *
      ∫⁻ w, f ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure t) =
    ∫⁻ w : EuclideanSpace ℝ (Fin 3),
      (f ‖w‖ * radialHeatConvolution t u w) * H w := by
  have hfu : Measurable (fun w => f ‖w‖ * H w) :=
    (hf.comp continuous_norm.measurable).mul hH
  have hinner (z : EuclideanSpace ℝ (Fin 3)) :
      (∫⁻ w, f ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure t) =
        ∫⁻ w, radialGaussianVectorDensity t (w - z) * (f ‖w‖ * H w) := by
    rw [← lintegral_map hfu (show Measurable (z + ·) from
      (continuous_const.add continuous_id).measurable),
      radialGaussianVectorMeasure_add_map_eq_density z t ht,
      lintegral_withDensity_eq_lintegral_mul volume
        (show Measurable (fun w => radialGaussianVectorDensity t (w - z)) from
          (measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)) hfu]
    rfl
  simp_rw [hinner]
  trans ∫⁻ z, ∫⁻ w, (u ‖z‖ * radialGaussianVectorDensity t (w - z)) * (f ‖w‖ * H w)
  · apply lintegral_congr
    intro z
    rw [← lintegral_const_mul _ (show Measurable (fun w =>
      radialGaussianVectorDensity t (w - z) * (f ‖w‖ * H w)) from
        ((measurable_radialGaussianVectorDensity t).comp (measurable_id.sub_const z)).mul hfu)]
    ac_rfl
  rw [lintegral_lintegral_swap (((hu.comp measurable_fst.norm).mul ((measurable_radialGaussianVectorDensity t).comp (measurable_snd.sub measurable_fst))).mul
    (hfu.comp measurable_snd)).aemeasurable]
  apply lintegral_congr
  intro w
  rw [lintegral_mul_const _ (show Measurable (fun z =>
    u ‖z‖ * radialGaussianVectorDensity t (w - z)) from
      (hu.comp continuous_norm.measurable).mul
        ((measurable_radialGaussianVectorDensity t).comp (measurable_const.sub measurable_id)))]
  conv_lhs => lhs; equals radialHeatConvolution t u w =>
    simp_rw [mul_comm (u _)]
    exact lintegral_radial_heat_density_reverse t ht u hu w
  ac_rfl

/-- A finite product of radial observation tests is measurable on the actual Wiener source. -/
theorem measurable_wienerRadial_product {n : ℕ} (times : Fin n → ℝ≥0)
    (f : Fin n → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun V => ∏ i, f i ‖wienerVectorEval (times i) V‖) :=
  Finset.measurable_prod Finset.univ fun i _ =>
    (hf i).comp (measurable_wienerVectorEval (times i)).norm

/-- Every finite radial history leaves a measurable radial density at its last Cartesian vector. -/
theorem exists_wienerRadial_endpoint_profile : ∀ (n : ℕ)
    (times : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → ℝ → ℝ≥0∞),
    (∀ i, 0 < times i) → StrictMono times → (∀ i, Measurable (f i)) →
    ∃ u : ℝ → ℝ≥0∞, Measurable u ∧ ∀ (H : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞),
      Measurable H →
      (∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
        H (wienerVectorEval (times (Fin.last n)) V) ∂wienerTripleMeasure) =
      ∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * H z := by
  intro n
  induction n with
  | zero =>
    intro times f hpos hmono hf
    let u := fun r => f 0 r * (ENNReal.ofReal (radialGaussianConstant (times 0)) *
      ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * times 0))))
    have hu : Measurable u := (hf 0).mul (measurable_const.mul
      (show Measurable (fun r => ENNReal.ofReal (Real.exp (-r ^ 2 / (2 * times 0)))) from by fun_prop))
    refine ⟨u, hu, ?_⟩
    intro H hH
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Fin.last_zero]
    rw [← lintegral_map (show Measurable (fun z : EuclideanSpace ℝ (Fin 3) => f 0 ‖z‖ * H z) from
      ((hf 0).comp continuous_norm.measurable).mul hH)
      (measurable_wienerVectorEval (times 0)), (wienerVectorEval_hasLaw (times 0)).map_eq,
      lintegral_radialGaussianVectorMeasure (times 0) (hpos 0) _
        (show Measurable (fun z : EuclideanSpace ℝ (Fin 3) => f 0 ‖z‖ * H z) from
          ((hf 0).comp continuous_norm.measurable).mul hH)]
    apply lintegral_congr
    grind
  | succ n ih =>
    intro times f hpos hmono hf
    let past := Fin.init times
    let fp := Fin.init f
    let s := times ((Fin.last n).castSucc)
    let dt := times (Fin.last _) - s
    have hlastlt : s < times (Fin.last _) := hmono (Fin.castSucc_lt_last _)
    have hdt : 0 < dt := tsub_pos_iff_lt.mpr hlastlt
    have hsum : s + dt = times (Fin.last _) := add_tsub_cancel_of_le hlastlt.le
    have hpast : ∀ i, past i ≤ s := fun i =>
      hmono.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i))
    obtain ⟨u, hu, hprofile⟩ := ih past fp (hpos ·.castSucc)
      (hmono.comp Fin.strictMono_castSucc) (hf ·.castSucc)
    let v := fun r => f (Fin.last _) r * radialHeatConvolution dt u (radialAxisVector r)
    have hv : Measurable v := (hf _).mul ((measurable_radialHeatConvolution dt u hu).comp (by
      apply (PiLp.continuous_toLp 2 _).measurable.comp
      exact measurable_pi_iff.mpr fun i => by split_ifs <;> fun_prop))
    refine ⟨v, hv, ?_⟩
    intro H hH
    let G := fun p : BrownianTriple × EuclideanSpace ℝ (Fin 3) =>
      (∏ i, fp i ‖wienerVectorEval (past i) p.1‖) * (f (Fin.last (n + 1)) ‖p.2‖ * H p.2)
    have hG : Measurable G :=
      ((measurable_wienerRadial_product past fp (hf ·.castSucc)).comp measurable_fst).mul
        (((hf _).comp measurable_snd.norm).mul (hH.comp measurable_snd))
    have hmk := wienerVector_deterministic_markov_lintegral s dt G hG
    dsimp only [G] at hmk
    simp_rw [wienerVectorEval_stop_of_le _ _ (hpast _), hsum] at hmk
    conv_lhs => equals ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) *
      (f (Fin.last _) ‖wienerVectorEval (times (Fin.last _)) V‖ *
        H (wienerVectorEval (times (Fin.last _)) V)) ∂wienerTripleMeasure =>
      apply lintegral_congr
      intro V
      rw [Fin.prod_univ_castSucc]
      ac_rfl
    rw [hmk]
    let K := fun z =>
      ∫⁻ w, f (Fin.last _) ‖z + w‖ * H (z + w) ∂radialGaussianVectorMeasure dt
    have hK : Measurable K := Measurable.lintegral_prod_right
      (((hf _).comp (measurable_fst.add measurable_snd).norm).mul
        (hH.comp (measurable_fst.add measurable_snd)))
    have hfactor : (∫⁻ V, ∫⁻ w, (∏ i, fp i ‖wienerVectorEval (past i) V‖) *
        (f (Fin.last _) ‖wienerVectorEval s V + w‖ * H (wienerVectorEval s V + w))
          ∂radialGaussianVectorMeasure dt ∂wienerTripleMeasure) =
        ∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) * K (wienerVectorEval s V) ∂wienerTripleMeasure := by
      apply lintegral_congr
      intro V
      exact lintegral_const_mul _
        (((hf _).comp (measurable_const.add measurable_id).norm).mul
          (hH.comp (measurable_const.add measurable_id)))
    have hpk := hprofile K hK
    change (∫⁻ V, (∏ i, fp i ‖wienerVectorEval (past i) V‖) * K (wienerVectorEval s V) ∂wienerTripleMeasure) = _ at hpk
    rw [hfactor, hpk,
      lintegral_radial_profile_heat dt hdt u _ hu (hf _) H hH]
    apply lintegral_congr
    intro w
    have hrot := radialHeatConvolution_eq_of_norm_eq dt hdt u hu w (radialAxisVector ‖w‖)
      (by rw [norm_radialAxisVector, abs_of_nonneg (norm_nonneg _)])
    simp [v, hrot]

/-- The spherical average of the longitudinal exponential, with its continuous zero value. -/
def radialAngularFactor (a r : ℝ) : ℝ :=
  if a * r = 0 then 1 else Real.sinh (a * r) / (a * r)

/-- The angular factor is measurable on its entire real state carrier. -/
theorem measurable_radialAngularFactor (a : ℝ) : Measurable (radialAngularFactor a) := Measurable.ite (measurableSet_eq_fun (measurable_const.mul measurable_id) measurable_const)
    measurable_const (((measurable_const.mul measurable_id).sinh).div (measurable_const.mul measurable_id))

/-- At zero tilt every direction has likelihood one. -/
theorem radialAngularFactor_zero (r : ℝ) : radialAngularFactor 0 r = 1 := by
  simp [radialAngularFactor, zero_mul]

/-- For a nonzero tilt and positive radius the angular average is the literal sinh quotient. -/
theorem radialAngularFactor_of_ne_zero (a r : ℝ) (ha : a ≠ 0) (hr : r ≠ 0) :
    radialAngularFactor a r = Real.sinh (a * r) / (a * r) := by
  simp [radialAngularFactor, mul_ne_zero ha hr]

/-- The angular likelihood is nonnegative at every nonnegative radius. -/
theorem radialAngularFactor_nonneg (a r : ℝ) (hr : 0 ≤ r) : 0 ≤ radialAngularFactor a r := by
  by_cases har : a * r = 0
  · simp only [radialAngularFactor, har, ite_true]; exact zero_le_one
  · have ha := left_ne_zero_of_mul har
    rw [radialAngularFactor_of_ne_zero a r ha (right_ne_zero_of_mul har), div_mul_eq_div_div]
    exact div_nonneg (sinh_div_nonneg_longitudinal a r ha hr) hr

/-- Cylindrical integration averages the longitudinal likelihood of any radial endpoint density. -/
theorem lintegral_radial_profile_angular (u : ℝ → ℝ≥0∞) (hu : Measurable u) (a : ℝ) :
    (∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ *
      ENNReal.ofReal (Real.exp (a * WithLp.ofLp z 0))) =
      ∫⁻ z : EuclideanSpace ℝ (Fin 3), u ‖z‖ * ENNReal.ofReal (radialAngularFactor a ‖z‖) := by
  by_cases ha : a = 0
  · subst a
    simp [zero_mul, Real.exp_zero, ENNReal.ofReal_one, radialAngularFactor_zero, mul_one]
  · have hm : Measurable (fun z : EuclideanSpace ℝ (Fin 3) => u ‖z‖ *
        ENNReal.ofReal (Real.exp (a * WithLp.ofLp z 0))) :=
      (hu.comp continuous_norm.measurable).mul (by fun_prop)
    have hm' : Measurable (fun z : EuclideanSpace ℝ (Fin 3) => u ‖z‖ *
        ENNReal.ofReal (radialAngularFactor a ‖z‖)) :=
      (hu.comp continuous_norm.measurable).mul
        ((measurable_radialAngularFactor a).comp continuous_norm.measurable).ennreal_ofReal
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hm,
      ← (PiLp.volume_preserving_toLp (Fin 3)).lintegral_comp hm', lintegral_three_radial_exp u hu a ha]
    have hr := lintegral_three_radial_zero (fun r => u r * ENNReal.ofReal (radialAngularFactor a r))
      (hu.mul (measurable_radialAngularFactor a).ennreal_ofReal)
    rw [hr]
    congr 1
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro r hr
    simp [mul_assoc, ← ENNReal.ofReal_mul (radialAngularFactor_nonneg a r hr.le)]
    congr 2
    rw [radialAngularFactor_of_ne_zero a r ha hr.ne']
    field_simp

/-- Drift only the first of the three actual coordinate paths. -/
def wienerTripleDrift (a : ℝ) (V : BrownianTriple) : BrownianTriple :=
  fun i => if i = 0 then driftedBrownianPath a (V i) else V i

/-- The drifted Wiener vector is precisely the vector inside the Rogers--Pitman norm. -/
theorem wienerVectorEval_drift (a : ℝ) (V : BrownianTriple) (t : ℝ≥0) :
    wienerVectorEval t (wienerTripleDrift a V) = rogersPitmanVectorAt a V t := by
  apply WithLp.ofLp_injective 2
  funext i
  dsimp only [wienerVectorEval, wienerTripleDrift, rogersPitmanVectorAt]
  split_ifs <;> simp only [driftedBrownianPath, ContinuousMap.coe_mk, add_zero]

/-- Finite-horizon Gaussian tilting acts on the actual independent Wiener triple. -/
theorem wienerTriple_drift_stopped_lintegral (a : ℝ) (T : ℝ≥0) (hT : T ≠ 0)
    (F : BrownianTriple → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ V, F (wienerTripleStop T (wienerTripleDrift a V)) ∂wienerTripleMeasure) =
    ∫⁻ V, brownianGaussianLikelihood a T (V 0 T) * F (wienerTripleStop T V) ∂wienerTripleMeasure := by
  /- Nonnegative stopped-path tests satisfy the finite-horizon Gaussian likelihood identity. -/
  have brownianFiniteTilt_stoppedPath_lintegral (F : BrownianPath → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ p, F (stopBrownianPath (driftedBrownianPath a p) T) ∂wienerPathMeasure) =
        ∫⁻ p, brownianGaussianLikelihood a T (p T)*F (stopBrownianPath p T) ∂wienerPathMeasure := by
    have hmStop : Measurable (stopBrownianPath · T) :=
      continuous_stopBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)
    calc
      _ = ∫⁻ q, F q ∂wienerPathMeasure.map (fun p => stopBrownianPath (driftedBrownianPath a p) T) :=
        (lintegral_map hF (hmStop.comp (continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk measurable_id)))).symm
      _ = ∫⁻ q, F q ∂(brownianFiniteTilt wienerPathMeasure a T).map (stopBrownianPath · T) := by
        rw [brownianFiniteTilt_stoppedPath_map wienerPathMeasure wienerPathMeasure_isBrownian.toIsPreBrownianReal a T hT]
      _ = ∫⁻ p, F (stopBrownianPath p T) ∂brownianFiniteTilt wienerPathMeasure a T := lintegral_map hF hmStop
    exact lintegral_withDensity_eq_lintegral_mul wienerPathMeasure
      ((measurable_brownianGaussianLikelihood a T).comp (ContinuousMap.measurable_eval T))
      (hF.comp hmStop)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => BrownianPath) 0
  have he : MeasurePreserving e wienerTripleMeasure (wienerPathMeasure.prod (Measure.pi (fun _ : Fin 2 => wienerPathMeasure))) :=
    measurePreserving_piFinSuccAbove
      _ 0
  have hmR :=
    ((measurable_brownianGaussianLikelihood a T).comp
      ((show Measurable (fun p : BrownianPath => p T) from ContinuousMap.measurable_eval T).comp
        (measurable_pi_apply 0))).mul
        (hF.comp (measurable_wienerTripleStop T))
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
      (fun V => F (wienerTripleStop T (wienerTripleDrift a V))),
    ← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
      (fun V => brownianGaussianLikelihood a T (V 0 T) * F (wienerTripleStop T V)),
    lintegral_prod_symm _ (show Measurable (fun p => F (wienerTripleStop T (wienerTripleDrift a (e.symm p)))) from
      (hF.comp ((measurable_wienerTripleStop T).comp (by
          apply measurable_pi_iff.mpr
          intro i
          dsimp only [wienerTripleDrift]
          split_ifs
          · exact continuous_driftedBrownianPath.measurable.comp (measurable_const.prodMk (measurable_pi_apply i))
          · fun_prop))).comp e.symm.measurable).aemeasurable,
    lintegral_prod_symm _ (show Measurable (fun p => brownianGaussianLikelihood a T (e.symm p 0 T) *
      F (wienerTripleStop T (e.symm p))) from hmR.comp e.symm.measurable).aemeasurable]
  apply lintegral_congr
  intro W
  let tail := fun i => stopBrownianPath (W i) T
  have hscalar := brownianFiniteTilt_stoppedPath_lintegral (fun p => F (e.symm (p, tail))) (hF.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
  have hstop (p : BrownianPath) : wienerTripleStop T (e.symm (p, W)) =
      e.symm (stopBrownianPath p T, tail) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  have hdrift (p : BrownianPath) : wienerTripleDrift a (e.symm (p, W)) =
      e.symm (driftedBrownianPath a p, W) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rfl
  simp_rw [hdrift, hstop]
  assumption

/-- The terminal radial likelihood for the drifted norm skeleton. -/
def radialTerminalLikelihood (a t r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a ^ 2 * t / 2)) * ENNReal.ofReal (radialAngularFactor a r)

/-- The terminal radial likelihood is measurable on the whole real state carrier. -/
theorem measurable_radialTerminalLikelihood (a t : ℝ) : Measurable (radialTerminalLikelihood a t) :=
  measurable_const.mul (measurable_radialAngularFactor a).ennreal_ofReal

/-- All finite Rogers--Pitman observation tests have the actual Cartesian terminal tilt. -/
theorem rogersPitman_skeleton_terminal_tilt {n : ℕ} (a : ℝ)
    (times : Fin (n + 1) → ℝ≥0) (hT : times (Fin.last n) ≠ 0)
    (hle : ∀ i, times i ≤ times (Fin.last n))
    (F : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ V, F (fun i => ‖rogersPitmanVectorAt a V (times i)‖) ∂wienerTripleMeasure) =
    ∫⁻ V, brownianGaussianLikelihood a (times (Fin.last n)) (V 0 (times (Fin.last n))) *
      F (wienerRadialSamples times V) ∂wienerTripleMeasure := by
  have h := wienerTriple_drift_stopped_lintegral a _ hT
    (fun V => F (wienerRadialSamples times V)) (hF.comp (measurable_wienerRadialSamples times))
  simp_rw [wienerRadialSamples_stop times _ hle] at h
  change (∫⁻ V, F (fun i => ‖wienerVectorEval (times i) (wienerTripleDrift a V)‖) ∂wienerTripleMeasure) = _ at h
  simp_rw [wienerVectorEval_drift] at h
  exact h

/-- The full drifted radial product test has the averaged terminal likelihood. -/
theorem rogersPitman_radial_product_terminal_likelihood (n : ℕ) (a : ℝ)
    (times : Fin (n + 1) → ℝ≥0) (f : Fin (n + 1) → ℝ → ℝ≥0∞)
    (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ V, (∏ i, f i ‖rogersPitmanVectorAt a V (times i)‖) ∂wienerTripleMeasure) =
    ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
      radialTerminalLikelihood a (times (Fin.last n)) ‖wienerVectorEval (times (Fin.last n)) V‖
        ∂wienerTripleMeasure := by
  have hF : Measurable (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [rogersPitman_skeleton_terminal_tilt a times (hpos _).ne'
    (fun i => hmono.monotone (Fin.le_last i)) _ hF]
  let c := ENNReal.ofReal (Real.exp (-a ^ 2 * times (Fin.last n) / 2))
  have hm : Measurable (fun V =>
      (∏ i, f i ‖wienerVectorEval (times i) V‖) *
        ENNReal.ofReal (Real.exp (a * V 0 (times (Fin.last n))))) :=
    (measurable_wienerRadial_product times f hf).mul
      (((show Measurable (fun x => ENNReal.ofReal (Real.exp (a * x))) from by fun_prop).comp
        ((show Measurable (fun p : BrownianPath => p _) from
          ContinuousMap.measurable_eval _).comp (measurable_pi_apply 0))))
  have hm' : Measurable (fun V =>
      (∏ i, f i ‖wienerVectorEval (times i) V‖) *
        ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval (times (Fin.last n)) V‖)) :=
    (measurable_wienerRadial_product times f hf).mul
      ((measurable_radialAngularFactor a).comp (measurable_wienerVectorEval _).norm).ennreal_ofReal
  trans c * ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
    ENNReal.ofReal (Real.exp (a * V 0 (times (Fin.last n)))) ∂wienerTripleMeasure
  · rw [← lintegral_const_mul c hm]
    apply lintegral_congr
    intro V
    dsimp only [brownianGaussianLikelihood, wienerRadialSamples, c]
    conv_lhs => lhs; rhs; rhs; equals (-a ^ 2 * (times (Fin.last n) : ℝ) / 2) + a * V 0 (times (Fin.last n)) =>
      ring
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl
  conv_lhs => rhs; equals ∫⁻ V, (∏ i, f i ‖wienerVectorEval (times i) V‖) *
    ENNReal.ofReal (radialAngularFactor a ‖wienerVectorEval (times (Fin.last n)) V‖) ∂wienerTripleMeasure =>
    obtain ⟨u, hu, hprofile⟩ := exists_wienerRadial_endpoint_profile n times f hpos hmono hf
    exact (hprofile _ (by fun_prop)).trans ((lintegral_radial_profile_angular u hu a).trans (hprofile _
      ((measurable_radialAngularFactor a).comp continuous_norm.measurable).ennreal_ofReal).symm)
  rw [← lintegral_const_mul c hm']
  apply lintegral_congr
  intro V
  dsimp only [radialTerminalLikelihood, c]
  ac_rfl

/-!
# Terminal tilt and the literal Doob density

The angular factor telescopes across the transition chain. Equality on measurable
rectangles then identifies the entire actual Rogers--Pitman skeleton.
Nonpositive state boundaries and the continuous zero-drift endpoint are retained throughout.
-/

/-- The angular factor is strictly positive for nonnegative drift at positive radius. -/
theorem radialAngularFactor_pos {a r : ℝ} (ha : 0 ≤ a) (hr : 0 < r) :
    0 < radialAngularFactor a r := by
  by_cases h0 : a = 0
  · rw [h0, radialAngularFactor_zero]; exact zero_lt_one
  · rw [radialAngularFactor_of_ne_zero a r h0 hr.ne']
    positivity

/-- Entrance densities differ from the Maxwell law by the terminal radial likelihood. -/
theorem conditionedPositiveEntranceDensity_radial_tilt {a t : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (r : ℝ) :
    conditionedPositiveEntranceDensity a t r = conditionedPositiveEntranceDensity 0 t r *
      (Real.exp (-a ^ 2 * t / 2) * radialAngularFactor a r) := by
  by_cases h0 : a = 0
  · subst a
    simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul, zero_div,
      Real.exp_zero, radialAngularFactor_zero, mul_one]
  · by_cases hr : 0 < r
    · rw [entranceDensity_eq_radialGaussian (lt_of_le_of_ne ha (Ne.symm h0)) ht hr,
        entranceDensity_zero_eq_radialGaussian ht hr,
        radialAngularFactor_of_ne_zero a r h0 hr.ne']
      conv_lhs => lhs; rhs; rhs; equals -r ^ 2 / (2 * t) + (-a ^ 2 * t / 2) => ring
      rw [Real.exp_add]
      field_simp
    · simp [conditionedPositiveEntranceDensity, ha, ht, hr, and_false, zero_mul]

/-- Positive-start Doob transitions differ by the angular ratio and Gaussian time factor. -/
theorem conditionedPositiveTransitionDensity_radial_tilt {a t x : ℝ}
    (ha : 0 ≤ a) (ht : 0 < t) (hx : 0 < x) (y : ℝ) :
    conditionedPositiveTransitionDensity a t x y =
      conditionedPositiveTransitionDensity 0 t x y * Real.exp (-a ^ 2 * t / 2) *
        radialAngularFactor a y / radialAngularFactor a x := by
  by_cases h0 : a = 0
  · subst a
    simp only [zero_pow (by decide : 2 ≠ 0), neg_zero, zero_mul, zero_div,
      Real.exp_zero, radialAngularFactor_zero, mul_one, div_one]
  · by_cases hy : 0 < y
    · rw [conditionedPositiveTransitionDensity_eq_sinh_gaussian_factor (lt_of_le_of_ne ha (Ne.symm h0)) ht hx hy,
        conditionedPositiveTransitionDensity_zero_eq_sinh_gaussian_factor ht hx hy,
        radialAngularFactor_of_ne_zero a x h0 hx.ne',
        radialAngularFactor_of_ne_zero a y h0 hy.ne']
      conv_lhs => lhs; lhs; rhs; rhs; equals (-a ^ 2 * t / 2) + (-x ^ 2 / (2 * t)) => ring
      rw [Real.exp_add]
      field_simp
    · simp only [conditionedPositiveTransitionDensity, ha, ht, hx, hy, and_false, ite_false,
        zero_mul, zero_div]

/-- A nonpositive final state kills every literal positive finite-dimensional density. -/
theorem conditionedPositiveFDDDensity_last_nonpos (a : ℝ) (n : ℕ)
    (times x : Fin (n + 1) → ℝ) (hx : x (Fin.last n) ≤ 0) :
    conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) = 0 := by
  cases n with
  | zero =>
    rw [List.ofFn_succ, List.ofFn_succ (f := x)]
    simp only [List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity,
      mul_one, Fin.last_zero] at *
    simp [conditionedPositiveEntranceDensity, not_lt.mpr hx, and_false]
  | succ n =>
    rw [conditionedPositiveFDDDensity_last_split a n times x]
    simp [conditionedPositiveTransitionDensity, not_lt.mpr hx, and_false, mul_zero]

/-- The complete real-valued skeleton density has precisely one terminal tilt. -/
theorem conditionedPositiveFDDDensity_radial_tilt : ∀ (n : ℕ) (a : ℝ)
    (times : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ),
    0 ≤ a → (∀ i, 0 < times i) → StrictMono times →
    conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) =
      conditionedPositiveFDDDensity 0 (List.ofFn times) (List.ofFn x) *
        (Real.exp (-a ^ 2 * times (Fin.last n) / 2) * radialAngularFactor a (x (Fin.last n))) := by
  intro n
  induction n with
  | zero =>
    intro a times x ha hpos hmono
    rw [List.ofFn_succ, List.ofFn_succ (f := x)]
    simp only [List.ofFn_zero, conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity,
      mul_one, Fin.last_zero]
    exact conditionedPositiveEntranceDensity_radial_tilt ha (hpos 0) _
  | succ n ih =>
    intro a times x ha hpos hmono
    rw [conditionedPositiveFDDDensity_last_split,
      conditionedPositiveFDDDensity_last_split 0 n times x]
    by_cases hx : 0 < x (Fin.last n).castSucc
    · rw [conditionedPositiveTransitionDensity_radial_tilt ha (sub_pos.mpr (hmono (Fin.castSucc_lt_last (Fin.last n)))) hx]
      have hpast := ih a (Fin.init times) (Fin.init x) ha (hpos ·.castSucc)
        (hmono.comp Fin.strictMono_castSucc)
      dsimp only [Fin.init] at hpast
      rw [hpast]
      have hcancel :=
        (radialAngularFactor_pos ha hx).ne'
      have hexp : Real.exp (-a ^ 2 * times (Fin.last n).castSucc / 2) *
          Real.exp (-a ^ 2 * (times (Fin.last _) - times (Fin.last n).castSucc) / 2) =
            Real.exp (-a ^ 2 * times (Fin.last _) / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      grind
    · have hn := le_of_not_gt hx
      rw [conditionedPositiveFDDDensity_last_nonpos a n _ _ hn,
        conditionedPositiveFDDDensity_last_nonpos 0 n (Fin.init times) (Fin.init x) hn]
      ring

/-- Applying the `max 0` convention preserves the terminal-tilt formula. -/
theorem conditionedPositiveFDDVectorDensity_radial_tilt (n : ℕ) (a : ℝ)
    (times : Fin (n + 1) → ℝ) (x : Fin (n + 1) → ℝ)
    (ha : 0 ≤ a) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    conditionedPositiveFDDVectorDensity a times x =
      conditionedPositiveFDDVectorDensity 0 times x *
        radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n)) := by
  have hn0 := conditionedPositiveFDDDensity_nonneg (le_refl 0) (List.ofFn times) (List.ofFn x) (by simp)
  simp only [conditionedPositiveFDDVectorDensity, max_eq_right (conditionedPositiveFDDDensity_nonneg ha (List.ofFn times) (List.ofFn x) (by simp)), max_eq_right hn0]
  rw [conditionedPositiveFDDDensity_radial_tilt n a times x ha hpos hmono,
    ENNReal.ofReal_mul hn0]
  by_cases hx : 0 < x (Fin.last n)
  · rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
    rfl
  · rw [conditionedPositiveFDDDensity_last_nonpos 0 n times x (le_of_not_gt hx)]
    simp

/-- Finite-dimensional measures are determined by all products of measurable nonnegative tests. -/
theorem finiteRealVector_measure_eq_of_product_tests (n : ℕ)
    (μ ν : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (h : ∀ (f : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      (∫⁻ x, ∏ i, f i (x i) ∂μ) = ∫⁻ x, ∏ i, f i (x i) ∂ν) : μ = ν := by
  let C := fun _ : Fin n => {S : Set ℝ | MeasurableSet S}
  have hspan : ∀ i, IsCountablySpanning (C i) := fun _ =>
    ⟨fun _ => univ, (fun _ => by unfold Membership.mem
                                 exact MeasurableSet.univ),
      by ext x; simp⟩
  have huniv := h (fun _ _ => 1) (fun _ => measurable_const)
  simp only [Finset.prod_const_one, lintegral_one] at huniv
  apply ext_of_generate_finite _ (generateFrom_eq_pi (fun _ => MeasurableSpace.generateFrom_measurableSet) hspan).symm (IsPiSystem.pi fun _ => MeasurableSpace.isPiSystem_measurableSet) ?_ huniv
  rintro S ⟨s, hs, rfl⟩
  have hms := mem_univ_pi.mp hs
  have htest := h (fun i => (s i).indicator (fun _ => 1))
    (fun i => measurable_const.indicator (hms i))
  have hind (x : Fin n → ℝ) : (∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)) =
      (univ.pi s).indicator (fun _ => 1) x := by
    by_cases hx : ∀ i, x i ∈ s i
    · simp [indicator_of_mem (mem_univ_pi.mpr hx), indicator_of_mem (hx _),
        Finset.prod_const_one]
    · rw [indicator_of_notMem (fun hx' => hx (mem_univ_pi.mp hx'))]
      obtain ⟨i, hi⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [hind] at htest
  have hmS : MeasurableSet (univ.pi s) := MeasurableSet.pi (to_countable _) (fun i _ => hms i)
  simpa only [lintegral_indicator hmS, setLIntegral_one] using htest

/-- Every full actual radial skeleton has the literal positive density at every drift. -/
theorem rogersPitman_radial_fdd_positive (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (times : Fin (n + 1) → ℝ≥0) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    wienerTripleMeasure.map (fun V i => ‖rogersPitmanVectorAt a V (times i)‖) =
      radialSkeletonDensityMeasure a (fun i => times i) := by
  /- Actual nonnegative tests of every zero-drift Wiener radial skeleton use the density
`conditionedPositiveFDDVectorDensity`. -/
  have lintegral_wienerRadialSamples_zeroDrift (F : (Fin (n + 1) → ℝ) → ℝ≥0∞)
      (hF : Measurable F) :
      (∫⁻ V, F (wienerRadialSamples times V) ∂wienerTripleMeasure) =
        ∫⁻ x, conditionedPositiveFDDVectorDensity 0 (fun i => times i) x * F x := by
    rw [← lintegral_map hF (measurable_wienerRadialSamples times),
      wienerRadialSamples_zeroDrift_fdd n times hpos hmono, radialSkeletonDensityMeasure,
      lintegral_withDensity_eq_lintegral_mul volume
        (measurable_conditionedPositiveFDDVectorDensity 0 _) hF]
    rfl
  have hm : Measurable (fun V => fun i => ‖rogersPitmanVectorAt a V (times i)‖) :=
    measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval (times i)).comp (measurable_rogersPitmanPath a)
  let _ : IsProbabilityMeasure (wienerTripleMeasure.map
      (fun V i => ‖rogersPitmanVectorAt a V (times i)‖)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply finiteRealVector_measure_eq_of_product_tests
  intro f hf
  have hprod : Measurable (fun x : Fin (n + 1) → ℝ => ∏ i, f i (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [lintegral_map hprod hm,
    rogersPitman_radial_product_terminal_likelihood n a times f hpos hmono hf]
  have htest : Measurable (fun x : Fin (n + 1) → ℝ => (∏ i, f i (x i)) *
      radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n))) :=
    hprod.mul ((measurable_radialTerminalLikelihood a _).comp (measurable_pi_apply _))
  change (∫⁻ V, (fun x => (∏ i, f i (x i)) *
    radialTerminalLikelihood a (times (Fin.last n)) (x (Fin.last n)))
      (wienerRadialSamples times V) ∂wienerTripleMeasure) = _
  rw [lintegral_wienerRadialSamples_zeroDrift _ htest, radialSkeletonDensityMeasure, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_conditionedPositiveFDDVectorDensity a _) hprod]
  apply lintegral_congr
  intro x
  dsimp only [Pi.mul_apply]
  rw [conditionedPositiveFDDVectorDensity_radial_tilt n a _ x ha
    (fun i => show 0 < (times i : ℝ) from hpos i) (fun i j hij => hmono hij)]
  ac_rfl

/-- The whole positive Rogers--Pitman path law has every exact finite-dimensional density. -/
theorem rogersPitmanWienerMeasure_fdd (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (times : Fin (n + 1) → ℝ≥0) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    (rogersPitmanWienerMeasure a).map (fun p i => p (times i)) =
      radialSkeletonDensityMeasure a (fun i => times i) := by
  rw [rogersPitmanWienerMeasure, rogersPitmanEntranceMeasure,
    Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_rogersPitmanPath a)]
  exact rogersPitman_radial_fdd_positive n a ha times hpos hmono

/-- Every negative radial candidate has the literal finite observation law. -/
theorem negativeRogersPitmanWienerMeasure_fdd (n : ℕ) (a : ℝ) (ha : 0 ≤ a)
    (times : Fin (n + 1) → ℝ≥0) (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) :
    (negativeRogersPitmanWienerMeasure a).map (fun p i => p (times i)) =
      volume.withDensity (fun x => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity a (List.ofFn fun i => times i) (List.ofFn x)))) := by
  rw [negativeRogersPitmanWienerMeasure, negativeRogersPitmanEntranceMeasure,
    Measure.map_map (measurable_pi_iff.mpr fun i => ContinuousMap.measurable_eval _) (measurable_negativeRogersPitmanPath a)]
  /- Reflection identifies the entire actual negative Rogers--Pitman skeleton with the density
`DOZZ.negativeConditionedFDDDensity`. -/
  let e := conditionedCoordinateNegEquiv (Fin (n + 1))
  have hm : Measurable (fun V : BrownianTriple => fun i => ‖rogersPitmanVectorAt a V (times i)‖) :=
    measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp (measurable_rogersPitmanPath a)
  have h := congrArg (fun μ : Measure (Fin (n + 1) → ℝ) => μ.map e)
    (rogersPitman_radial_fdd_positive n a ha times hpos hmono)
  rw [Measure.map_map e.measurable hm, radialSkeletonDensityMeasure_map_neg] at h
  exact h

/-- Unconditional realization of the full negative conditioned law at every nonnegative drift. -/
theorem negativeRogersPitmanWienerMeasure_isConditioned (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a (negativeRogersPitmanWienerMeasure a) := by
  refine ⟨ha, inferInstance, (by
      apply (ae_map_iff (measurable_negativeRogersPitmanPath a).aemeasurable
        ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))).mpr
      exact wienerTriple_zero_ae.mono (negativeRogersPitmanPath_zero a)), ?_⟩
  intro n hn times hpos hmono
  cases n with
  | zero => omega
  | succ n => exact negativeRogersPitmanWienerMeasure_fdd n a ha times hpos hmono

/-- The actual GFF-derived Wiener construction supplies conditioned entrance existence for every drift. -/
theorem exists_negativeConditionedBrownianLaw_of_wiener (a : ℝ) (ha : 0 ≤ a) :
    ∃ Q : Measure BrownianPath, IsNegativeConditionedBrownianLaw a Q :=
  ⟨negativeRogersPitmanWienerMeasure a, negativeRogersPitmanWienerMeasure_isConditioned a ha⟩

/-- Every conditioned entrance law agrees with the concrete unconditional Wiener realization.
This identifies the whole continuous-path law, including all measurable future events. -/
theorem negativeConditionedBrownianLaw_eq_wiener (a : ℝ) {Q : Measure BrownianPath}
    (hQ : IsNegativeConditionedBrownianLaw a Q) : Q = negativeRogersPitmanWienerMeasure a := isNegativeConditionedBrownianLaw_eq a hQ
    (negativeRogersPitmanWienerMeasure_isConditioned a hQ.1)

/-!
# Compact-time convergence of sampled entrance-path interpolants

The error of linear interpolation is controlled by the continuity modulus of the sampled path.
This is the deterministic ingredient used to identify whole-path marginal limits of the common
quantile grids. It requires no additional process moment estimate.
-/

/-- The positive sampling time at grid index `k`. -/
def couplingGridSampleTime (δ : ℝ) (hδ : 0 < δ) (k : ℕ) : ℝ≥0 :=
  ⟨((k : ℝ) + 1) * δ, by positivity⟩

theorem couplingGridSampleTime_coe (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    couplingGridSampleTime δ hδ k = (k + 1) * δ := rfl

/-- Convex interpolation retains a common endpoint error bound. -/
theorem coupling_convex_error {x y b r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hx : |x - b| ≤ ε) (hy : |y - b| ≤ ε) :
    |(1 - r) * x + r * y - b| ≤ ε := by
  obtain ⟨hxlo, hxhi⟩ := abs_le.mp hx
  obtain ⟨hylo, hyhi⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> nlinarith

/-- Interpolation error is bounded by the sampled path's modulus over one grid cell. -/
theorem couplingGridInterpolant_error {δ ε : ℝ} (hδ : 0 < δ)
    (p : BrownianPath) (hp0 : p 0 = 0) (n : ℕ) (x : ConditionedEntranceGridPath n)
    (hsample : ∀ i : Fin (n + 1), (x i).1 = p (couplingGridSampleTime δ hδ i.val))
    (t : ℝ≥0) (ht : t ≤ (n + 1) * δ)
    (hmodulus : ∀ s : ℝ≥0, |(s : ℝ) - t| ≤ δ → |p s - p t| ≤ ε) :
    |couplingGridInterpolant δ n x t - p t| ≤ ε := by
  induction n with
  | zero =>
      have ht' : t ≤ δ := by simpa using ht
      have hzero := hmodulus 0 (by
        change |0 - (t : ℝ)| ≤ δ
        rw [abs_le]
        constructor <;> linarith [NNReal.coe_nonneg t])
      have hfirst := hmodulus (couplingGridSampleTime δ hδ 0) (by
        rw [couplingGridSampleTime_coe]
        norm_num only [Nat.cast_zero, zero_add, one_mul]
        rw [abs_le]
        constructor <;> linarith [NNReal.coe_nonneg t])
      rw [hp0] at hzero
      have hs0 := hsample 0
      simp only [Fin.val_zero] at hs0
      rw [← hs0] at hfirst
      have h := coupling_convex_error (couplingRamp_nonneg 0 δ t)
        (couplingRamp_le_one 0 δ t) hzero hfirst
      change |(x 0).1 * couplingRamp 0 δ t - p t| ≤ ε
      grind
  | succ n ih =>
      by_cases hbefore : t ≤ (n + 1) * δ
      · exact couplingGridInterpolant_before_append hδ n x t hbefore ▸ ih (Fin.init x) (hsample ·.castSucc) hbefore
      · have hold : |p (couplingGridSampleTime δ hδ n) - p t| ≤ ε := hmodulus _ (by
          rw [couplingGridSampleTime_coe]
          grind)
        have hnew : |p (couplingGridSampleTime δ hδ (n + 1)) - p t| ≤ ε := hmodulus _ (by
          rw [couplingGridSampleTime_coe, abs_le]
          push_cast at ht ⊢
          constructor <;> nlinarith)
        have hsampleOld := hsample (Fin.last n).castSucc
        have hsampleNew := hsample (Fin.last (n + 1))
        simp only [Fin.val_castSucc, Fin.val_last] at hsampleOld hsampleNew
        rw [← hsampleOld] at hold
        rw [← hsampleNew] at hnew
        exact couplingGridInterpolant_after_append hδ n x t (le_of_not_ge hbefore) ▸ coupling_convex_error (couplingRamp_nonneg _ _ _) (couplingRamp_le_one _ _ _) hold hnew

/-- Compact-uniform convergence is convergence in the actual continuous-path carrier. -/
theorem couplingGridInterpolant_tendsto
    (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ)
    (hmesh : Tendsto δ atTop (𝓝 0))
    (hhorizon : Tendsto (fun m => (N m + 1) * δ m) atTop atTop)
    (p : BrownianPath) (hp0 : p 0 = 0)
    (x : ∀ m, ConditionedEntranceGridPath (N m))
    (hsample : ∀ m (i : Fin (N m + 1)),
      (x m i).1 = p (couplingGridSampleTime (δ m) (hδ m) i.val)) :
    Tendsto (fun m => couplingGridInterpolant (δ m) (N m) (x m)) atTop (𝓝 p) := by
  /- Sampled interpolants converge uniformly on each compact time set as mesh shrinks and horizon
increases. Both mesh and horizon may vary without any relation beyond these two limits. -/
  have couplingGridInterpolant_tendstoUniformlyOn (K : Set ℝ≥0) (hK : IsCompact K) :
      TendstoUniformlyOn (fun m => couplingGridInterpolant (δ m) (N m) (x m)) p atTop K := by
    obtain ⟨T, hTpos, hT⟩ := compact_nonnegative_times_bounded K hK
    let B : ℝ≥0 := ⟨T + 1, by positivity⟩
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨η, hηpos, hη⟩ := Metric.uniformContinuousOn_iff_le.mp (isCompact_Icc.uniformContinuousOn_of_continuous p.continuous.continuousOn) (ε / 2) (by positivity)
    filter_upwards [(hmesh.eventually (gt_mem_nhds hηpos)), (hmesh.eventually (gt_mem_nhds (show 0 < 1 by norm_num))), ((tendsto_atTop.1 hhorizon) T)] with m hm hm1 hmT
    intro t ht
    have htT := hT t ht
    have htB : t ∈ Icc 0 B := ⟨zero_le, by change t ≤ T + 1; linarith⟩
    have herror := couplingGridInterpolant_error _ p hp0 _ _ (hsample m)
      t (htT.trans hmT) (by
        intro s hs
        have hdist := hs.trans hm.le
        refine hη s ?_ t htB hdist
        refine ⟨zero_le, ?_⟩
        change s ≤ T + 1
        have hbound := (abs_le.mp hs).2
        linarith)
    rw [Real.dist_eq, abs_sub_comm]
    bound
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  exact couplingGridInterpolant_tendstoUniformlyOn

/-- Sample a path in the positive finite-grid carrier, using a harmless fixed value whenever
one of its finitely many evaluations is nonpositive. -/
def couplingPositivePathSamples (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (p : BrownianPath) : ConditionedEntranceGridPath n :=
  fun i => if hp : 0 < p (couplingGridSampleTime δ hδ i.val) then
    ⟨p (couplingGridSampleTime δ hδ i.val), hp⟩ else ⟨1, by norm_num⟩

theorem couplingPositivePathSamples_eq {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (p : BrownianPath) (i : Fin (n + 1))
    (hp : 0 < p (couplingGridSampleTime δ hδ i.val)) :
    (couplingPositivePathSamples δ hδ n p i).1 = p (couplingGridSampleTime δ hδ i.val) := by
  rw [couplingPositivePathSamples, dite_eq_left hp]

theorem measurable_couplingPositivePathSamples {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measurable (couplingPositivePathSamples δ hδ n) := by
  apply measurable_pi_iff.mpr
  intro i
  let f : BrownianPath → ℝ := fun p =>
    if 0 < p (couplingGridSampleTime δ hδ i.val) then
      p (couplingGridSampleTime δ hδ i.val) else 1
  have heq : (couplingPositivePathSamples δ hδ n · i) =
      (fun p => ⟨f p, (by
        dsimp [f]
        split_ifs with hp
        · exact hp
        · norm_num)⟩) := by
    funext p
    apply Subtype.ext
    dsimp only [couplingPositivePathSamples, f]
    split_ifs <;> rfl
  exact heq ▸ ((ContinuousMap.measurable_eval _).ite
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)) measurable_const).subtype_mk

/-- The sampled interpolant is an actual measurable whole-path random variable. -/
theorem measurable_couplingSampledInterpolant {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    Measurable (fun p => couplingGridInterpolant δ n (couplingPositivePathSamples δ hδ n p)) :=
  (measurable_couplingGridInterpolant δ n).comp (measurable_couplingPositivePathSamples hδ n)

/-- Whole-path marginal convergence follows directly from continuous sampled paths and dominated
convergence for bounded continuous tests; no independence of grid increments is required here. -/
theorem couplingSampledInterpolant_probability_tendsto
    (Q : ProbabilityMeasure BrownianPath)
    (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ)
    (hmesh : Tendsto δ atTop (𝓝 0))
    (hhorizon : Tendsto (fun m => (N m + 1) * δ m) atTop atTop)
    (hzero : ∀ᵐ p ∂(Q : Measure BrownianPath), p 0 = 0)
    (hpositive : ∀ᵐ p ∂(Q : Measure BrownianPath), ∀ m (i : Fin (N m + 1)),
      0 < p (couplingGridSampleTime (δ m) (hδ m) i.val)) :
    Tendsto (fun m => Q.map (fun p => couplingGridInterpolant (δ m) (N m)
      (couplingPositivePathSamples (δ m) (hδ m) (N m) p))) atTop (𝓝 Q) := by
  have hlim := coupling_probabilityMap_tendsto_of_ae Q
    _ id
    (fun m => measurable_couplingSampledInterpolant _ _) measurable_id (by
      filter_upwards [hzero, hpositive] with p hp0 hp
      /- Positive sampled paths with a zero start are recovered in the compact-open limit. -/
      apply couplingGridInterpolant_tendsto δ hδ N hmesh hhorizon p hp0
      intro m i
      exact couplingPositivePathSamples_eq _ _ p i (hp m i))
  convert hlim using 2
  symm
  apply Subtype.ext
  exact Measure.map_id

/-- The positive unconditional Rogers--Pitman candidate as a path probability law. -/
def rogersPitmanWienerProbability (a : ℝ) : ProbabilityMeasure BrownianPath :=
  ProbabilityMeasure.map (⟨wienerTripleMeasure, inferInstance⟩ : ProbabilityMeasure BrownianTriple)
    (rogersPitmanPath a)

/-- A single positive-time radial evaluation is strictly positive almost surely. A drift-free
coordinate already rules out the zero vector; no all-time polarity theorem is used. -/
theorem rogersPitmanWienerProbability_eval_positive_ae (a : ℝ) (t : ℝ≥0) (ht : 0 < t) :
    ∀ᵐ p ∂(rogersPitmanWienerProbability a : Measure BrownianPath), 0 < p t := by
  have hB := wienerTriple_coordinate_isBrownian (1 : Fin 3)
  let _ := nullSingletonClass_gaussianReal (μ := (0 : ℝ)) ht.ne'
  have hnonzero : ∀ᵐ V ∂wienerTripleMeasure, V 1 t ≠ 0 := by
    have hmeasure : wienerTripleMeasure {V | V 1 t = 0} = 0 :=
      ((hB.hasLaw_eval t).measure_eq (measurableSet_singleton (0 : ℝ))).trans (measure_singleton 0)
    apply ae_iff.mpr
    simpa only [not_not] using hmeasure
  apply (ae_map_iff (measurable_rogersPitmanPath a).aemeasurable
    (measurableSet_lt measurable_const (ContinuousMap.measurable_eval t))).mpr
  filter_upwards [hnonzero] with V hV
  unfold DFunLike.coe Preorder.toLT
  apply norm_pos_iff.mpr
  intro hzero
  apply hV
  simpa [rogersPitmanVectorAt] using congrArg (· (1 : Fin 3)) hzero

/-- The entire countable collection of sampled radial evaluations is positive on one event. -/
theorem rogersPitmanWienerProbability_samples_positive_ae
    (a : ℝ) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ) :
    ∀ᵐ p ∂(rogersPitmanWienerProbability a : Measure BrownianPath),
      ∀ m (i : Fin (N m + 1)), 0 < p (couplingGridSampleTime (δ m) (hδ m) i.val) := by
  apply ae_all_iff.mpr
  intro m
  apply ae_all_iff.mpr
  intro i
  apply rogersPitmanWienerProbability_eval_positive_ae
  change 0 < (i.val + 1) * δ m
  bound

/-- Reflecting the positive path law gives exactly the negative radial candidate. -/
theorem rogersPitmanWienerProbability_map_neg (a : ℝ) :
    (rogersPitmanWienerProbability a).map (fun p => -p) =
      negativeRogersPitmanWienerProbability a := by
  apply Subtype.ext
  change (wienerTripleMeasure.map (rogersPitmanPath a)).map (fun p => -p) =
    wienerTripleMeasure.map (negativeRogersPitmanPath a)
  rw [Measure.map_map measurable_neg (measurable_rogersPitmanPath a)]
  rfl

/-- Once the norm path's sampled finite law is identified, the actual coupled grid marginal
converges to the unconditional radial path law. -/
theorem couplingInterpolatedGridProbability_marginal_tendsto_of_sample_law
    (v : ℕ → ℝ≥0) (δ : ℕ → ℝ) (hδ : ∀ m, 0 < δ m) (N : ℕ → ℕ)
    (hmesh : Tendsto δ atTop (𝓝 0))
    (hhorizon : Tendsto (fun m => (N m + 1) * δ m) atTop atTop)
    (hsampled : ∀ m j,
      conditionedPositiveEntranceGridMeasure (v j) (δ m) (fun _ => δ m)
        (NNReal.coe_nonneg (v j)) (hδ m) (fun _ => hδ m) (N m) =
      (rogersPitmanWienerProbability (v j) : Measure BrownianPath).map
        (couplingPositivePathSamples (δ m) (hδ m) (N m)))
    (j : ℕ) :
    Tendsto (fun m => (couplingInterpolatedGridProbability v (δ m) (hδ m) (N m)).map
      (fun F => F j)) atTop (𝓝 (negativeRogersPitmanWienerProbability (v j))) := by
  have heq (m : ℕ) :
      (couplingInterpolatedGridProbability v _ (hδ m) (N m)).map (fun F => F j) =
      (rogersPitmanWienerProbability (v j)).map (fun p =>
        -(couplingGridInterpolant (δ m) _
          (couplingPositivePathSamples _ (hδ m) (N m) p))) := by
    apply Subtype.ext
    change (couplingInterpolatedGridMeasure v (δ m) (hδ m) (N m)).map _ = _
    rw [couplingInterpolatedGridMeasure_coordinate_map, hsampled m j]
    have hnegative : Measurable (fun x : ConditionedEntranceGridPath (N m) =>
        -(couplingGridInterpolant (δ m) (N m) x)) :=
      (measurable_couplingGridInterpolant (δ m) (N m)).neg
    rw [Measure.map_map hnegative (measurable_couplingPositivePathSamples (hδ m) (N m))]
    rfl
  simp_rw [heq]
  /- The negative interpolated candidate converges to the negative radial path probability law. -/
  let a := v j
  have rogersPitman_sampledInterpolant_probability_tendsto :
      Tendsto (fun m => (rogersPitmanWienerProbability a).map (fun p =>
        couplingGridInterpolant (δ m) (N m) (couplingPositivePathSamples (δ m) (hδ m) (N m) p)))
        atTop (𝓝 (rogersPitmanWienerProbability a)) := couplingSampledInterpolant_probability_tendsto _ δ hδ N hmesh hhorizon
    (by
        apply (ae_map_iff (measurable_rogersPitmanPath a).aemeasurable
          ((measurableSet_singleton 0).preimage (ContinuousMap.measurable_eval 0))).mpr
        exact wienerTriple_zero_ae.mono (rogersPitmanPath_zero a))
    (rogersPitmanWienerProbability_samples_positive_ae a δ hδ N)
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (rogersPitman_sampledInterpolant_probability_tendsto)
    continuous_neg
  rw [rogersPitmanWienerProbability_map_neg] at hlim
  have hcomp (m : ℕ) : ((rogersPitmanWienerProbability a).map (fun p =>
      couplingGridInterpolant (δ m) _ (couplingPositivePathSamples _ (hδ m) (N m) p))).map
      (fun p => -p) = (rogersPitmanWienerProbability a).map (fun p =>
        -couplingGridInterpolant (δ m) _ (couplingPositivePathSamples _ (hδ m) (N m) p)) := by
    apply Subtype.ext
    exact Measure.map_map measurable_neg (measurable_couplingSampledInterpolant _ _)
  simp_rw [hcomp] at hlim
  exact hlim

/-- The dyadic mesh `(1/2)^m`. -/
def couplingDyadicMesh (m : ℕ) : ℝ := (1 / 2 : ℝ) ^ m

/-- Sample through horizon `m+1`, then use the constant terminal extension. -/
def couplingDyadicLastIndex (m : ℕ) : ℕ := (m + 1) * 2 ^ m - 1

theorem couplingDyadicMesh_pos (m : ℕ) : 0 < couplingDyadicMesh m := by
  unfold couplingDyadicMesh
  positivity

theorem couplingDyadicMesh_tendsto : Tendsto couplingDyadicMesh atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The terminal sample time is exactly the growing horizon, including the initial dyadic level. -/
theorem couplingDyadicHorizon (m : ℕ) :
    (couplingDyadicLastIndex m + 1) * couplingDyadicMesh m = m + 1 := by
  conv_lhs => lhs; equals (m + 1) * 2 ^ m =>
    exact_mod_cast by
      apply Nat.sub_add_cancel
      have hpos : 0 < (m + 1) * 2 ^ m := by positivity
      exact hpos
  rw [couplingDyadicMesh]
  have hcancel : 2 ^ m * (1 / 2 : ℝ) ^ m = 1 := by
    rw [← mul_pow]
    norm_num
  grind

theorem couplingDyadicHorizon_tendsto :
    Tendsto (fun m => (couplingDyadicLastIndex m + 1) * couplingDyadicMesh m)
      atTop atTop := by
  simp_rw [couplingDyadicHorizon]
  exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

/-!
# Exact common-grid marginals and the ordered two-sided coupling

The quantile chain and the actual Rogers--Pitman samples have the same full skeleton density.
This discharges the finite-grid law identity needed by the existing joint compactness construction.
The real extension retains every quantitative drift bound before two independent copies are taken.
-/

/-- Forget the positive subtypes in a finite sampled path. -/
def couplingGridRealCoords (n : ℕ) (x : ConditionedEntranceGridPath n) : Fin (n + 1) → ℝ :=
  fun i => (x i).1

theorem measurable_couplingGridRealCoords (n : ℕ) : Measurable (couplingGridRealCoords n) :=
  measurable_pi_iff.mpr fun i => measurable_subtype_coe.comp (measurable_pi_apply i)

/-- Forgetting positive subtypes is a measurable embedding, so it detects entire grid laws. -/
theorem couplingGridRealCoords_measurableEmbedding (n : ℕ) :
    MeasurableEmbedding (couplingGridRealCoords n) := by
  let e := (MeasurableEquiv.subtypePiEquivPi
    (p := fun (_ : Fin (n + 1)) (r : ℝ) => 0 < r)).symm
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} := by
    have heq : {x : Fin (n + 1) → ℝ | ∀ i, 0 < x i} =
        ⋂ i : Fin (n + 1), {x : Fin (n + 1) → ℝ | 0 < x i} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
    exact heq ▸ MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
  exact (MeasurableEmbedding.subtype_coe hS).comp e.measurableEmbedding

/-- The scalar entrance quantile chain is an actual probability law. -/
theorem coupling_scalarGrid_isProbability (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    IsProbabilityMeasure (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ
      (fun _ => hδ) n) := by
  let v : Unit → ℝ≥0 := fun _ => ⟨a, ha⟩
  let _ := coupledEntranceGridMeasure_isProbabilityMeasure v δ (fun _ => δ) hδ (fun _ => hδ) n
  have h := coupledEntranceGridMeasure_coordinate_map v δ (fun _ => δ) hδ (fun _ => hδ) () n
  exact h.symm ▸ (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).mpr inferInstance

/-- The full real-coordinate past and next quantile state have the literal density kernel. -/
theorem coupling_scalarGrid_next_joint (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)).map
      (fun x => (couplingGridRealCoords n (Fin.init x), (x (Fin.last (n + 1))).1)) =
      ((conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n).map
        (couplingGridRealCoords n)).compProd
          ((radialSkeletonTransitionDensityKernel a δ).comap (fun x => x (Fin.last n))
            (measurable_pi_apply _)) := by
  let μ := conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n
  let μ' := conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) (n + 1)
  let J := fun x : ConditionedEntranceGridPath (n + 1) =>
    (couplingGridRealCoords n (Fin.init x), (x (Fin.last _)).1)
  have hmJ : Measurable J :=
    ((measurable_couplingGridRealCoords n).comp (measurable_pi_iff.mpr fun i =>
      measurable_pi_apply i.castSucc)).prodMk (measurable_subtype_coe.comp (measurable_pi_apply _))
  let _ := coupling_scalarGrid_isProbability a ha δ hδ (n + 1)
  let _ := coupling_scalarGrid_isProbability a ha δ hδ n
  let _ : IsProbabilityMeasure (μ'.map J) := (Measure.isProbabilityMeasure_map_iff hmJ.aemeasurable).mpr inferInstance
  apply Measure.ext_prod
  intro A B hA hB
  let A' := couplingGridRealCoords n ⁻¹' A
  let B' := (Subtype.val : ConditionedPositiveState → ℝ) ⁻¹' B
  have hA' := hA.preimage (measurable_couplingGridRealCoords n)
  have hB' : MeasurableSet B' := hB.preimage measurable_subtype_coe
  have hrect := conditionedPositiveEntranceGridMeasure_markov_rect a δ (fun _ => δ)
    ha hδ (fun _ => hδ) n A' B' hA' hB'
  have hmPair : Measurable (fun x : ConditionedEntranceGridPath (n + 1) =>
      (Fin.init x, x (Fin.last _))) :=
    (measurable_pi_iff.mpr (measurable_pi_apply ·.castSucc)).prodMk (measurable_pi_apply _)
  rw [Measure.map_apply hmPair (hA'.prod hB')] at hrect
  rw [Measure.map_apply hmJ (hA.prod hB), Measure.compProd_apply_prod hA hB]
  have he : J ⁻¹' (A ×ˢ B) = (fun x =>
      (Fin.init x, x (Fin.last _))) ⁻¹' (A' ×ˢ B') := rfl
  change μ' _ = _
  rw [he, hrect,
    setLIntegral_map hA (Kernel.measurable_coe _ hB) (measurable_couplingGridRealCoords n)]
  apply setLIntegral_congr_fun hA'
  intro x hx
  have hmap := congrArg (· B)
    (conditionedPositiveTransitionSubtypeMeasure_map_coe a δ ha hδ (x (Fin.last n)))
  rw [Measure.map_apply measurable_subtype_coe hB] at hmap
  dsimp only
  rw [hmap, Kernel.comap_apply, radialSkeletonTransitionDensityKernel_apply]
  rfl

/-- The actual arithmetic observation times are positive. -/
theorem couplingGridSampleTimes_pos (δ : ℝ) (hδ : 0 < δ) (n : ℕ) (i : Fin (n + 1)) :
    0 < couplingGridSampleTime δ hδ i.val := by
  change 0 < _ * δ
  positivity

/-- The full real-coordinate quantile grid law has the literal skeleton density. -/
theorem coupling_scalarGrid_real_density (a : ℝ) (ha : 0 ≤ a) (δ : ℝ) (hδ : 0 < δ) : ∀ n : ℕ,
    (conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n).map
      (couplingGridRealCoords n) = radialSkeletonDensityMeasure a
        (fun i : Fin (n + 1) => ((i.val : ℝ) + 1) * δ) := by
  intro n
  induction n with
  | zero =>
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable (measurable_couplingGridRealCoords 0),
      radialSkeletonDensityMeasure_one_map a ha _ (by simpa using hδ)]
    simpa [e, couplingGridRealCoords, Function.comp_def] using
      conditionedPositiveEntranceGridMeasure_initial_law a δ _ ha hδ (fun _ => hδ)
  | succ n ih =>
    let e := radialSkeletonLastSplit (n + 1)
    apply e.measurableEmbedding.map_injective
    rw [Measure.map_map e.measurable (measurable_couplingGridRealCoords (n + 1))]
    unfold Function.comp
    conv_lhs => arg 1; equals (fun x => (couplingGridRealCoords n (Fin.init x), (x (Fin.last _)).1)) =>
      funext x
      apply Prod.ext
      · rw [radialSkeletonLastSplit_fst]; rfl
      · rfl
    rw [coupling_scalarGrid_next_joint, ih, radialSkeletonDensityMeasure_last_compProd a ha n]
    conv_rhs => rhs; arg 1; rhs; simp only [Fin.val_last, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
    rfl

/-- The common-quantile scalar grid is exactly the sampled unconditional Rogers--Pitman path law. -/
theorem conditionedPositiveEntranceGridMeasure_eq_radial_samples (a : ℝ) (ha : 0 ≤ a)
    (δ : ℝ) (hδ : 0 < δ) (n : ℕ) :
    conditionedPositiveEntranceGridMeasure a δ (fun _ => δ) ha hδ (fun _ => hδ) n =
      (rogersPitmanWienerProbability a : Measure BrownianPath).map (couplingPositivePathSamples δ hδ n) := by
  /- Actual positive path samples have the same full real-coordinate skeleton density. -/
  have rogersPitman_positive_samples_real_density :
      ((rogersPitmanWienerProbability a : Measure BrownianPath).map
        (couplingPositivePathSamples δ hδ n)).map (couplingGridRealCoords n) =
        radialSkeletonDensityMeasure a (fun i => (i.val + 1) * δ) := by
    have couplingGridSampleTimes_strictMono :
        StrictMono (fun i : Fin (n + 1) => couplingGridSampleTime δ hδ i.val) := by
      intro i j hij
      change (i.val + 1) * δ < (j.val + 1) * δ
      have hcast : (i.val : ℝ) < j.val := by exact_mod_cast hij
      gcongr
    rw [Measure.map_map (measurable_couplingGridRealCoords n) (measurable_couplingPositivePathSamples hδ n)]
    rw [Measure.map_congr (by
      filter_upwards [rogersPitmanWienerProbability_samples_positive_ae a _
        (fun _ => hδ) (fun _ => n)] with p hp
      funext i
      exact couplingPositivePathSamples_eq hδ n p i (hp 0 i))]
    have h := rogersPitmanWienerMeasure_fdd n a ha
      _ (couplingGridSampleTimes_pos δ hδ n)
        (couplingGridSampleTimes_strictMono)
    assumption
  apply (couplingGridRealCoords_measurableEmbedding n).map_injective
  rw [coupling_scalarGrid_real_density a ha δ hδ n,
    rogersPitman_positive_samples_real_density]

/-- The negative radial probability law is the same concrete measure for which
`DOZZ.IsNegativeConditionedBrownianLaw` is proved. -/
theorem negativeRogersPitmanWienerProbability_isConditioned (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a (negativeRogersPitmanWienerProbability a) := by
  exact negativeRogersPitmanWienerMeasure_isConditioned a ha

/-- Actual common dyadic grids supply an unconditional countable ordered radial family. -/
theorem exists_ordered_countable_radial_family (v : ℕ → ℝ≥0) :
    ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
      (∀ j, Q.map (· j) = negativeRogersPitmanWienerProbability (v j)) ∧
      ∀ᵐ F ∂(Q : Measure (ℕ → BrownianPath)), F ∈ negativeEntranceOrderSet (fun j => v j) := by
  /- The actual common-quantile interpolants have an ordered joint subsequential limit with the
prescribed unconditional radial marginals, conditional only on the finite sampled-law identity. -/
  have exists_ordered_radial_countable_family_of_sample_law
      (hsampled : ∀ m j,
        conditionedPositiveEntranceGridMeasure (v j) (couplingDyadicMesh m) (fun _ => couplingDyadicMesh m)
          (NNReal.coe_nonneg (v j)) (couplingDyadicMesh_pos m) (fun _ => couplingDyadicMesh_pos m) (couplingDyadicLastIndex m) =
        (rogersPitmanWienerProbability (v j)).map
          (couplingPositivePathSamples (couplingDyadicMesh m) (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m))) :
      ∃ Q : ProbabilityMeasure (ℕ → BrownianPath),
        (∀ j, Q.map (· j) = negativeRogersPitmanWienerProbability (v j)) ∧
        ∀ᵐ F ∂(Q : Measure (ℕ → BrownianPath)),
          F ∈ negativeEntranceOrderSet (fun j => v j) := by
    apply conditioned_countable_ordered_path_limit _
      (fun m => couplingInterpolatedGridProbability v _ (couplingDyadicMesh_pos m) (couplingDyadicLastIndex m))
      _
    · exact couplingInterpolatedGridProbability_marginal_tendsto_of_sample_law
        v couplingDyadicMesh couplingDyadicMesh_pos couplingDyadicLastIndex couplingDyadicMesh_tendsto couplingDyadicHorizon_tendsto hsampled
    · intro m
      exact couplingInterpolatedGridMeasure_order_ae v _ _ _
  apply exists_ordered_radial_countable_family_of_sample_law
  intro m j
  exact conditionedPositiveEntranceGridMeasure_eq_radial_samples _ _
    _ _ _

/-- Rational reindexing of the actual joint limit retains every marginal and simultaneous order bound. -/
theorem exists_ordered_rational_radial_family :
    ∃ Q : ProbabilityMeasure (ℚ → BrownianPath),
      (∀ q : ℚ, 0 ≤ q → Q.map (· q) = negativeRogersPitmanWienerProbability q) ∧
      ∀ᵐ F ∂(Q : Measure (ℚ → BrownianPath)), F ∈ negativeEntranceOrderSet ((↑)) := by
  obtain ⟨Q, hQlaw, hQorder⟩ := exists_ordered_countable_radial_family (fun j => ⟨couplingEnumeratedDrift j, le_max_right _ _⟩)
  refine ⟨Q.map couplingRationalReindex, ?_, ?_⟩
  · intro q hq
    apply Subtype.ext
    dsimp [Subtype.val]
    rw [Measure.map_map (measurable_pi_apply q) measurable_couplingRationalReindex]
    have h := congrArg (fun R : ProbabilityMeasure BrownianPath => (R : Measure BrownianPath))
      (hQlaw (couplingRationalEnumeration q))
    change (Q : Measure (ℕ → BrownianPath)).map _ = _ at h
    exact h ▸ congrArg (fun a => (negativeRogersPitmanWienerProbability a : Measure BrownianPath)) (by
      have hqR : 0 ≤ (q : ℝ) := by exact_mod_cast hq
      change couplingEnumeratedDrift _ = q
      simp only [couplingEnumeratedDrift, Equiv.symm_apply_apply, max_eq_left hqR])
  · apply (ae_map_iff measurable_couplingRationalReindex.aemeasurable
      (isClosed_negativeEntranceOrderSet ((↑))).measurableSet).mpr
    exact hQorder.mono couplingRationalReindex_mem_orderSet

/-- Fix the proved rational joint law for the concrete two-sided realization. -/
def orderedRationalWienerProbability : ProbabilityMeasure (ℚ → BrownianPath) :=
  Classical.choose exists_ordered_rational_radial_family

/-- Every nonnegative rational coordinate has its actual conditioned Wiener marginal. -/
theorem orderedRationalWienerProbability_marginal (q : ℚ) (hq : 0 ≤ q) :
    orderedRationalWienerProbability.map (· q) = negativeRogersPitmanWienerProbability q :=
  (Classical.choose_spec exists_ordered_rational_radial_family).1 q hq

/-- Every real coordinate of the extended joint family has the literal conditioned law. -/
theorem orderedRationalWienerProbability_real_law (a : ℝ) (ha : 0 ≤ a) :
    IsNegativeConditionedBrownianLaw a
      (orderedRationalWienerProbability.map
        (orderedRationalPathExtension · a)) :=
  orderedRationalPathExtension_real_law_of_radial _ (Classical.choose_spec exists_ordered_rational_radial_family).2
    orderedRationalWienerProbability_marginal negativeRogersPitmanWienerProbability_isConditioned a ha

/-- Two independent copies of the entire rational family form the concrete two-sided source. -/
def orderedWienerCouplingMeasure :
    Measure ((ℚ → BrownianPath) × (ℚ → BrownianPath)) :=
  (orderedRationalWienerProbability : Measure (ℚ → BrownianPath)).prod
    (orderedRationalWienerProbability : Measure (ℚ → BrownianPath))

instance isProbabilityMeasure_orderedWienerCouplingMeasure :
    IsProbabilityMeasure orderedWienerCouplingMeasure := by
  unfold orderedWienerCouplingMeasure
  infer_instance

/-- The concrete all-real family satisfies every clause of the ordered characterization
`DOZZ.IsOrderedTwoSidedConditionedCoupling`. -/
theorem orderedWienerCouplingMeasure_isOrdered :
    IsOrderedTwoSidedConditionedCoupling orderedWienerCouplingMeasure realDriftCouplingOfRationalPaths :=
  by
  /- Only real-drift marginal identification remains in the final conditional assembly. The
  simultaneous order event, path continuity, measurability and two-half independence are proved. -/
  refine ⟨?_, ae_of_all _ realDriftCouplingOfRationalPaths_order_and_limit⟩
  intro a ha
  exact independentEntranceCopies_twoSided (F := fun a F => orderedRationalPathExtension F a) ⟨(measurable_orderedRationalPathExtension_at a).aemeasurable, orderedRationalWienerProbability_real_law a ha⟩

/-- The comparison theorem supplies a common coupling on a suitable measurable carrier.
Brownian foundations `thm:comparison` constructs the rational-parameter coupling and extends it;
this statement leaves the carrier existential instead of imposing the real-indexed product
sigma algebra. The negative-path bounds reverse the source's positive-path inequalities. -/
theorem twoSidedConditionedBrownian_orderedCoupling_exists :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (B : ℝ → Ω → BrownianPath × BrownianPath),
      IsProbabilityMeasure P ∧ IsOrderedTwoSidedConditionedCoupling P B := ⟨(ℚ → BrownianPath) × (ℚ → BrownianPath), inferInstance, orderedWienerCouplingMeasure,
    realDriftCouplingOfRationalPaths, inferInstance, orderedWienerCouplingMeasure_isOrdered⟩

end DOZZ.Proofs
