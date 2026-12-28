module

public import DOZZ.Brownian.Coupling.VectorMarkov
import DOZZ.Brownian.ReflectionRLimit
import DOZZ.Brownian.Lateral.UpperConditionedBlocks
import DOZZ.Brownian.Coupling.RadialTransition
public import DOZZ.Brownian.ConditionedEntranceProbability
public import DOZZ.Brownian.ConditionedFDDMeasure
public import DOZZ.Brownian.ConditionedKernelProbability
public import DOZZ.Brownian.Coupling.GaussianRadius
public import DOZZ.Brownian.ReflectionExponentBounds
public import DOZZ.Brownian.LateralUnitBlock.LateralInverse
public import DOZZ.Statements.GMC.GmcRootedMeasure
public import DOZZ.Statements.GFFStructure.DiskGreenKernel

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Classical

namespace DOZZ.Proofs

/-- Split a finite real vector into its initial block and final coordinate. -/
def radialSkeletonLastSplit (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).trans
    (MeasurableEquiv.prodComm : ℝ × (Fin n → ℝ) ≃ᵐ ((Fin n → ℝ) × ℝ))

variable (a : ℝ) (n : ℕ) (ha : 0 ≤ a) (x : Fin (n + 1) → ℝ) (times : Fin (n + 2) → ℝ)

/-- Splitting the last coordinate preserves literal Lebesgue volume. -/
theorem radialSkeletonLastSplit_measurePreserving :
    MeasurePreserving (radialSkeletonLastSplit n) := by
  exact (show MeasurePreserving (Prod.swap : ℝ × (Fin n → ℝ) → (Fin n → ℝ) × ℝ) by
      apply Measure.measurePreserving_swap <;> assumption ).comp (volume_preserving_piFinSuccAbove (fun _  => ℝ) (Fin.last n))

/-- Its initial block is the actual `Fin.init`, without reordering observations. -/
theorem radialSkeletonLastSplit_fst :
    (radialSkeletonLastSplit n x).1 = Fin.init x := by
  funext i
  simp [radialSkeletonLastSplit]
  rfl

/-- Its final coordinate is the actual last observation. -/
theorem radialSkeletonLastSplit_snd :
    (radialSkeletonLastSplit n x).2 = x (Fin.last n) := rfl

/-- The literal finite-dimensional density measure in positive coordinates. -/
def radialSkeletonDensityMeasure (a : ℝ) {n : ℕ} (times : Fin n → ℝ) : Measure (Fin n → ℝ) :=
  volume.withDensity (conditionedPositiveFDDVectorDensity a times)

/-- Last-coordinate factorization of the positive density before applying `ofReal`. -/
theorem conditionedPositiveFDDDensity_last_split (x : Fin (n + 2) → ℝ) :
    conditionedPositiveFDDDensity a (List.ofFn times) (List.ofFn x) =
      conditionedPositiveFDDDensity a (List.ofFn (Fin.init times)) (List.ofFn (Fin.init x)) *
        conditionedPositiveTransitionDensity a (times (Fin.last (n + 1)) - times  (Fin.last n).castSucc )
          (x  (Fin.last n).castSucc ) (x (Fin.last (n + 1))) := by
  rw [List.ofFn_succ' times, List.ofFn_succ' x]
  simp only [List.concat_eq_append]
  change conditionedPositiveFDDDensity a ( List.ofFn (Fin.init times)  ++ _)
    ( List.ofFn (Fin.init x)  ++ _) = _
  rw [List.ofFn_succ (f := Fin.init times), List.ofFn_succ (f := Fin.init x), List.cons_append, List.cons_append, conditionedPositiveFDDDensity_append_split  _ _ _ _ _ _ (by simp), conditionedPositiveLastTime_ofFn_tail, conditionedPositiveLastState_ofFn_tail]
  simp only [conditionedPositiveTimeChainDensity, mul_one]
  rfl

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
theorem radialSkeletonTransitionDensityKernel_apply (dt x : ℝ) :
    radialSkeletonTransitionDensityKernel a dt x = conditionedPositiveTransitionMeasure a dt x := by
  rw [radialSkeletonTransitionDensityKernel, Kernel.withDensity_apply _
    (measurable_conditionedPositiveTransitionDensity_pair  dt).ennreal_ofReal, Kernel.const_apply]
  rfl

/-- Integrating against a fiber preserves the explicit nonnegative transition density. -/
theorem radialSkeletonTransitionDensityKernel_lintegral {dt x : ℝ} {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ y, F y ∂radialSkeletonTransitionDensityKernel a dt x  =
      ∫⁻ y, F y * ENNReal.ofReal (conditionedPositiveTransitionDensity a dt x y) := by
  rw [radialSkeletonTransitionDensityKernel_apply, conditionedPositiveTransitionMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable  fun y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt x y)  from
        ((measurable_conditionedPositiveTransitionDensity_pair  dt).comp
          (measurable_const.prodMk measurable_id)).ennreal_ofReal) hF]
  apply lintegral_congr
  intro y
  exact mul_comm ..

include ha

/-- The final FDD factor is an actual composition-product with the literal transition-density kernel. -/
theorem radialSkeletonDensityMeasure_last_compProd :
    (radialSkeletonDensityMeasure a times).map (radialSkeletonLastSplit (n + 1)) =
      (radialSkeletonDensityMeasure a (Fin.init times)) ⊗ₘ
        (radialSkeletonTransitionDensityKernel a
          (times (Fin.last (n + 1)) - times ((Fin.last n).castSucc))).comap
            (fun x  => x (Fin.last n)) (measurable_pi_apply _) := by
  rw [show (radialSkeletonDensityMeasure ..).map _ = volume.withDensity  fun p => conditionedPositiveFDDVectorDensity a (Fin.init times) p.1 * ENNReal.ofReal (conditionedPositiveTransitionDensity a (times (Fin.last (n + 1)) - times  (Fin.last n).castSucc ) (p.1 (Fin.last n)) p.2)  by
      rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv _ (radialSkeletonLastSplit_measurePreserving _) (measurable_conditionedPositiveFDDVectorDensity  times)]
      apply withDensity_congr_ae
      filter_upwards [] with p
      rw [Function.comp_apply, show ∀ (times x : Fin _ → ℝ), conditionedPositiveFDDVectorDensity a times x = conditionedPositiveFDDVectorDensity a (Fin.init times) (Fin.init x) * ENNReal.ofReal (conditionedPositiveTransitionDensity a (times (Fin.last (n + 1)) - times  (Fin.last n).castSucc ) (x  (Fin.last n).castSucc ) (x (Fin.last (n + 1)))) by
          grind [conditionedPositiveFDDVectorDensity, conditionedPositiveFDDDensity_nonneg, conditionedPositiveFDDDensity_last_split, ENNReal.ofReal_mul]]
      have hf := radialSkeletonLastSplit_fst _ ((radialSkeletonLastSplit (n + 1)).symm p)
      have hs := radialSkeletonLastSplit_snd _ ((radialSkeletonLastSplit (n + 1)).symm p)
      rw [MeasurableEquiv.apply_symm_apply] at hf hs
      have hv := congrFun hf (Fin.last n)
      change p.1 _ = (radialSkeletonLastSplit _).symm p _ at hv
      grind]
  let dt := times (Fin.last (n + 1)) - times  (Fin.last n).castSucc 
  have hm : Measurable (Function.uncurry fun (x : Fin (n + 1) → ℝ) y =>
     ENNReal.ofReal (conditionedPositiveTransitionDensity a dt (x (Fin.last n)) y)) := by
    change Measurable fun p : _ =>
     ENNReal.ofReal _
    exact ((measurable_conditionedPositiveTransitionDensity_pair (ν := a) dt).comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd : Measurable fun p : (Fin (n + 1) → ℝ) × ℝ => (p.1 (Fin.last n), p.2))).ennreal_ofReal
  rw [show (radialSkeletonTransitionDensityKernel a dt).comap
      _ (measurable_pi_apply _) =
      (Kernel.const _ volume).withDensity
        _ by
      ext x S hS
      rw [Kernel.comap_apply, radialSkeletonTransitionDensityKernel_apply, Kernel.withDensity_apply _ hm,
        Kernel.const_apply]
      rfl, radialSkeletonDensityMeasure]
  have hf : IsSFiniteKernel ((Kernel.const (Fin (n + 1) → ℝ) volume).withDensity
      fun x y => ENNReal.ofReal (conditionedPositiveTransitionDensity a dt (x (Fin.last n)) y)) := by
    apply Kernel.IsSFiniteKernel.withDensity
    simp
  grind [Measure.withDensity_compProd_withDensity, measurable_conditionedPositiveFDDVectorDensity, Measure.compProd_const, Measure.volume_eq_prod]

/-- A one-coordinate FDD is exactly the literal entrance measure. -/
theorem radialSkeletonDensityMeasure_one_map {times : Fin 1 → ℝ} (ht : 0 < times 0) :
    (radialSkeletonDensityMeasure a times).map (MeasurableEquiv.funUnique (Fin 1) ℝ) =
      conditionedPositiveEntranceMeasure a (times 0) := by
  rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv (μ := volume) (ν := volume) (MeasurableEquiv.funUnique (Fin 1) ℝ) (volume_preserving_funUnique _ ℝ) (measurable_conditionedPositiveFDDVectorDensity (ν := a) times), conditionedPositiveEntranceMeasure]
  apply withDensity_congr_ae
  filter_upwards [] with y
  change ENNReal.ofReal _ = _
  simp [conditionedPositiveFDDDensity, conditionedPositiveTimeChainDensity]

omit ha

/-- Reflection of the literal positive FDD measure is the literal negative FDD measure. -/
theorem radialSkeletonDensityMeasure_map_neg (times : Fin n → ℝ) :
    (radialSkeletonDensityMeasure a times).map (conditionedCoordinateNegEquiv (Fin n)) =
      volume.withDensity  fun x => ENNReal.ofReal (max 0
        (negativeConditionedFDDDensity a (List.ofFn times) (List.ofFn x)))  := by
  let e := conditionedCoordinateNegEquiv (Fin n)
  rw [radialSkeletonDensityMeasure, map_withDensity_of_measurePreserving_equiv   e ⟨e.measurable, map_conditionedCoordinateNegEquiv_volume _⟩ (measurable_conditionedPositiveFDDVectorDensity (ν := a) times)]
  apply withDensity_congr_ae
  filter_upwards [] with x
  change ENNReal.ofReal (max 0 (conditionedPositiveFDDDensity a _
    (List.ofFn fun i => -_))) = _
  have h := negativeConditionedFDDDensity_reflect (ν := a) (List.ofFn times) (List.ofFn fun i => -x i)
  simp only [List.map_ofFn, Function.comp_def, neg_neg] at h
  grind

/-- Actual nonnegative tests of every zero-drift Wiener radial skeleton use the density
`conditionedPositiveFDDVectorDensity`. -/
theorem lintegral_wienerRadialSamples_zeroDrift {times : Fin (n + 1) → ℝ≥0} (hpos : ∀ i, 0 < times i) (hmono : StrictMono times) {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
     ∫⁻ V, F (wienerRadialSamples times V) ∂wienerTripleMeasure  =
      ∫⁻ x, conditionedPositiveFDDVectorDensity 0 (fun i =>  times i ) x * F x := by
  rw [← lintegral_map hF (measurable_wienerRadialSamples times),
    (show ∀ (n : ℕ) (times : Fin (n + 1) → ℝ≥0), (∀ i, 0 < times i) → StrictMono times → wienerTripleMeasure.map (wienerRadialSamples times) = radialSkeletonDensityMeasure 0 (fun i => (times i : ℝ)) by
      intro n
      induction n with
      | zero =>
        intro times hpos hmono
        let e := MeasurableEquiv.funUnique (Fin 1) ℝ
        apply e.measurableEmbedding.map_injective
        rw [Measure.map_map e.measurable (measurable_wienerRadialSamples times),
          radialSkeletonDensityMeasure_one_map 0 (le_refl 0) (hpos 0)]
        have h := rogersPitmanVectorAt_norm_hasLaw (t := ((times default) : ℝ≥0)) 0 (le_refl 0) (hpos 0)
        rw [show (fun V  => ‖rogersPitmanVectorAt ..‖) =
             fun V => ‖wienerVectorEval ((times default) : ℝ≥0) V‖  by
            simp [rogersPitmanVectorAt, wienerVectorEval]] at h
        exact h.map_eq
      | succ n ih =>
        intro times hpos hmono
        let past := Fin.init times
        let s := times ((Fin.last n).castSucc)
        let dt := times (Fin.last (n + 1)) - s
        have hlastlt : s < _ := hmono (Fin.castSucc_lt_last _)
        let e := radialSkeletonLastSplit (n + 1)
        apply e.measurableEmbedding.map_injective
        rw [Measure.map_map e.measurable (measurable_wienerRadialSamples times)]
        change wienerTripleMeasure.map (fun V => e _) = _
        rw [show (fun V => e _) =
            (fun V => (wienerRadialSamples past V, ‖wienerVectorEval (s + dt) V‖)) by
            funext V
            apply Prod.ext
            · rw [radialSkeletonLastSplit_fst]
              rfl
            · rw [radialSkeletonLastSplit_snd, add_tsub_cancel_of_le hlastlt.le]
              rfl, show wienerTripleMeasure.map _ = (wienerTripleMeasure.map _) ⊗ₘ (radialSkeletonTransitionDensityKernel 0 dt).comap (fun x  => x (Fin.last n)) (measurable_pi_apply _) by
            have htimes : ∀ i, past i ≤ s := (fun i => hmono.monotone (Fin.strictMono_castSucc.monotone (Fin.le_last i)))
            have hlast : past _ = s := rfl
            have ht  := (tsub_pos_iff_lt.mpr hlastlt)
            apply Measure.ext_of_lintegral
            intro F hF
            rw [lintegral_map hF ((measurable_wienerRadialSamples past).prodMk (measurable_wienerVectorEval _).norm),
              show (∫⁻ V, F _ ∂wienerTripleMeasure) = ∫⁻ V, ∫⁻ y, F _ * ENNReal.ofReal _ ∂volume ∂wienerTripleMeasure by
                have hG : Measurable  fun p : BrownianTriple × ℝ => F (wienerRadialSamples past p.1, p.2)  :=
                  hF.comp (((measurable_wienerRadialSamples past).comp measurable_fst).prodMk measurable_snd)
                have h := wienerRadial_deterministic_markov_lintegral s dt ((hpos _) : 0 < s) ht hG
                simpa only [(fun V => wienerRadialSamples_stop s past V htimes)] using h,
              Measure.lintegral_compProd hF, lintegral_map hF.lintegral_kernel_prod_right' (measurable_wienerRadialSamples past)]
            apply lintegral_congr
            intro V
            rw [Kernel.comap_apply, radialSkeletonTransitionDensityKernel_lintegral _ (by fun_prop)]
            simp [wienerRadialSamples, hlast], ih past (fun i => hpos i.castSucc) (hmono.comp Fin.strictMono_castSucc),
          radialSkeletonDensityMeasure_last_compProd 0 n (le_refl 0), NNReal.coe_sub hlastlt.le]
        rfl) n times hpos hmono, radialSkeletonDensityMeasure,
    lintegral_withDensity_eq_lintegral_mul volume
      (measurable_conditionedPositiveFDDVectorDensity  _) hF]
  rfl

end DOZZ.Proofs
