module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedRecursionInitial
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalInternalFaces
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.SurvivalOccupation
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.AutonomyGenerator
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitMassCoefficientIntegral
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.VisitRecursionUnconditionalFinite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Filter Real
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open scoped ENNReal
open HypoellipticAleksandrov MeasureTheory ProbabilityTheory Set

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam)

/-- The actual Green kernels satisfy the source's finite alternating identity. -/
theorem enlargedAlternating_green
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let GA := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T
    let GW := enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
    let GO := enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
    let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P
    GO P = visitInitialGreen P (visitEntranceInterval c) GW +
      ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) + GO ∘ₘ gamma N := by
  apply alternating_green_of_nested_splitting
  · exact (enlargedInitial_nested hH hLE hlam hLam A c J s T hT P hP).1
  · intro n
    exact (enlargedEntrance_nested hH hLE hlam hLam A c J s T hT P hP n).1
  · intro n
    exact (enlargedOutgoing_nested hH hLE hlam hLam A c J s T hT P n).1

/-- The actual exit kernels satisfy the source's finite alternating identity. -/
theorem enlargedAlternating_exit
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (hT : s < T)
    (P : Point) (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let EA := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
    let EW := enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
    let EO := enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
    let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P
    let outer := finiteUnionExitSet J.toFiniteUnion s T
    EO P = visitInitialExit P (visitEntranceInterval c) outer EW +
      ∑ n ∈ Finset.range N,
        ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) +
          EO ∘ₘ gamma N := by
  apply alternating_exit_of_nested_splitting
  · exact (enlargedInitial_nested hH hLE hlam hLam A c J s T hT P hP).2
  · intro n
    exact (enlargedEntrance_nested hH hLE hlam hLam A c J s T hT P hP n).2
  · intro n
    exact (enlargedOutgoing_nested hH hLE hlam hLam A c J s T hT P n).2

/-- Actual active Green mixtures are supported in the open active velocity interval. -/
theorem enlargedGreenMixture_ae_active (c : Clock) (J : Interval) (T : ℝ)
    (mu : Measure Point) :
    ∀ᵐ q ∂(enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T ∘ₘ mu),
      q.velocity 0 ∈ c.active := by
  classical
  apply Measure.ae_comp_of_ae_ae
    (isOpen_Ioo.measurableSet.preimage ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Eventually.of_forall
  intro p
  change ∀ᵐ q ∂(if hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T then
    finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩) else 0), q.velocity 0 ∈ c.active
  split
  · rename_i hp
    exact (visitUnionGreen_ae_velocity hH hLE hlam hLam A (visitActiveUnion c J) T
      (enlargedVisitPole _ T ⟨p, hp⟩)).mono fun q hq =>
        ((visitActiveUnion_carrier c J).le hq).1
  · simp only [ae_zero, eventually_bot]

/-- Literal finite-piece active domination in the source open physical observation strip. -/
theorem enlarged_piece_domination
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ) (P : Point)
    (hP : s ≤ P.time ∧ P.time < T ∧ P.velocity 0 ∈ J.carrier) (N : ℕ) :
    let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
    let GA := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T
    let EA := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
    let GO := enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T
    let outer := finiteUnionExitSet J.toFiniteUnion s T
    (∑ n ∈ Finset.range N, ((EA ∘ₘ gamma n).restrict outer)) univ ≤ 1 ∧
      (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤
        (GO P).restrict {p | p.velocity 0 ∈ c.active} := by
  classical
  dsimp only
  let gamma := enlargedVisitEntrance hH hLE hlam hLam A c J s T P
  let GA := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let GW := enlargedVisitGreenKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
  let GO := enlargedVisitGreenKernel hH hLE hlam hLam A J.toFiniteUnion T
  let EA := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) T
  let EW := enlargedVisitExitKernel hH hLE hlam hLam A (visitWaitingUnion c J) T
  let EO := enlargedVisitExitKernel hH hLE hlam hLam A J.toFiniteUnion T
  let beta := enlargedVisitOutgoing hH hLE hlam hLam A c J s T P
  let outer := finiteUnionExitSet J.toFiniteUnion s T
  have hT := hP.1.trans_lt hP.2.1
  have hG := enlargedAlternating_green hH hLE hlam hLam A c J s T hT P hP N
  have hE := enlargedAlternating_exit hH hLE hlam hLam A c J s T hT P hP N
  have hGle : (∑ n ∈ Finset.range N, GA ∘ₘ gamma n) ≤ GO P := by
    rw [hG]
    calc
      _ ≤ ∑ n ∈ Finset.range N, (GA ∘ₘ gamma n + GW ∘ₘ beta n) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  have hEle : (∑ n ∈ Finset.range N, (EA ∘ₘ gamma n).restrict outer) ≤ EO P := by
    rw [hE]
    calc
      _ ≤ ∑ n ∈ Finset.range N,
          ((EA ∘ₘ gamma n).restrict outer + (EW ∘ₘ beta n).restrict outer) :=
        Finset.sum_le_sum (fun _ _ => le_add_of_nonneg_right (Measure.zero_le _))
      _ ≤ _ := (le_add_of_nonneg_left (Measure.zero_le _)).trans
        (le_add_of_nonneg_right (Measure.zero_le _))
  have hmass : EO P univ = 1 := by
    have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion T :=
      ⟨hP.2.1, by simpa only [Interval.toFiniteUnion_carrier] using hP.2.2⟩
    change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion T then
      finiteUnionExit hH hLE hlam hLam A J.toFiniteUnion T
        (enlargedVisitPole _ T ⟨P, h⟩) else 0) univ = 1
    rw [dite_eq_left hp, measure_univ]
  refine ⟨(hEle univ).trans_eq hmass, ?_⟩
  have hs : ∀ᵐ p ∂(∑ n ∈ Finset.range N, GA ∘ₘ gamma n), p.velocity 0 ∈ c.active := by
    apply ae_finsetSum_measure_iff.mpr
    intro n _
    exact enlargedGreenMixture_ae_active hH hLE hlam hLam A c J T (gamma n)
  have hrestrict := Measure.restrict_mono (subset_refl {p : Point | p.velocity 0 ∈ c.active})
    hGle
  have hr : (∑ n ∈ Finset.range N, GA ∘ₘ gamma n).restrict
      {p | p.velocity 0 ∈ c.active} = ∑ n ∈ Finset.range N, GA ∘ₘ gamma n :=
    Measure.restrict_eq_self_of_ae_mem hs
  rw [hr] at hrestrict
  exact hrestrict

/-- Reinserting physical time is a measurable coordinate map. -/
theorem enlargedTerminalPoint_measurable (b : ℝ) : Measurable (enlargedTerminalPoint b) := by
  unfold enlargedTerminalPoint
  exact (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk ((measurable_pi_iff.mpr (fun _ => measurable_fst)).prodMk
      (measurable_pi_iff.mpr (fun _ => measurable_snd))))

/-- The full-space occupation has the literal iterated physical kernel action. -/
theorem enlargedFullSpaceOccupation_lintegral (P : Point) (T : ℝ)
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂enlargedFullSpaceOccupation hH hLE hlam hLam A P T) =
      ∫⁻ t in Ioc 0 T, ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
          (P.position 0, P.velocity 0) := by
  have hm : Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) := by
    unfold enlargedTerminalPoint
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add measurable_fst).prodMk
        ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
  unfold enlargedFullSpaceOccupation
  rw [lintegral_map hF hm]
  exact Measure.lintegral_compProd (hF.comp hm)

/-- Full-space occupation can equally be integrated over the literal elapsed-time subtype. -/
theorem enlargedFullSpaceOccupation_elapsed_lintegral (P : Point) (T : ℝ) (hT : 0 < T)
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂enlargedFullSpaceOccupation hH hLE hlam hLam A P T) =
      ∫⁻ t : ElapsedTime (ENNReal.ofReal T),
        ∫⁻ z, F (enlargedTerminalPoint (P.time + t.1) z)
          ∂kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t.1)
            (P.position 0, P.velocity 0) ∂elapsedVolume (ENNReal.ofReal T) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let f := fun t : ℝ => ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
    ∂kernelXV E (toNNReal t) (P.position 0, P.velocity 0)
  have hm : Measurable (fun tz : ℝ × Z => F (enlargedTerminalPoint (P.time + tz.1) tz.2)) := by
    apply hF.comp
    unfold enlargedTerminalPoint
    exact (KineticPoint.measurable_equivProd_symm 1).comp
      ((measurable_const.add measurable_fst).prodMk
        ((measurable_pi_iff.mpr (fun _ => measurable_fst.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr (fun _ => measurable_snd.comp measurable_snd))))
  have hf : Measurable f := hm.lintegral_kernel_prod_right'
    (κ := physicalElapsedKernel E (P.position 0, P.velocity 0))
  have he : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ENNReal.ofReal T} = Ioo 0 T := by
    ext t
    simp only [mem_ofPred_eq, mem_Ioo, ENNReal.ofReal_lt_ofReal_iff hT]
  have hmap : (elapsedVolume (ENNReal.ofReal T)).map Subtype.val = volume.restrict (Ioo 0 T) :=
    (map_comap_subtype_coe (measurableSet_elapsedTime (ENNReal.ofReal T)) volume).trans
      (congrArg (fun B => volume.restrict B) he)
  rw [enlargedFullSpaceOccupation_lintegral hH hLE hlam hLam A P T F hF]
  rw [← lintegral_map hf measurable_subtype_coe, hmap, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]

/-- Time autonomy identifies an absolute native query with the scalar elapsed kernel. -/
theorem enlargedFullSpace_native_elapsed_lintegral (P : Point) (t : ℝ) (ht : 0 ≤ t)
    (F : Point → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩
      ∂(fullSpaceEvolution hH hLE hlam hLam A).2.master
        (wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position)) =
      ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
        ∂kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal t)
          (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let q := wholeSpaceQuery P.time (P.time + t) (by linarith) P.velocity P.position
  have hq : autonomousQueryShift (-P.time) q =
      wholeQuery (toNNReal t) (P.position 0, P.velocity 0) := by
    apply Subtype.ext
    dsimp [autonomousQueryShift, q, wholeQuery, wholeSpaceQuery]
    rw [max_eq_left ht]
    have hx : (fun _ : Fin 1 => P.position 0) = P.position := by
      funext i
      exact congrArg P.position (Subsingleton.elim 0 i)
    have hv : (fun _ : Fin 1 => P.velocity 0) = P.velocity := by
      funext i
      exact congrArg P.velocity (Subsingleton.elim 0 i)
    rw [hx, hv]
    congr 1 <;> ring
  have hk := fullspace_kernel_timeShift A E
    (fullSpaceEvolution_spec hH hLE hlam hLam A) (-P.time) q
  rw [hq] at hk
  change (∫⁻ w, F ⟨P.time + t, w.2, w.1⟩ ∂E.2.master q) =
    ∫⁻ z, F (enlargedTerminalPoint (P.time + t) z)
      ∂(E.2.master (wholeQuery (toNNReal t) (P.position 0, P.velocity 0))).map nativeToXV
  have hm := lintegral_map
    (hF.comp (enlargedTerminalPoint_measurable (P.time + t))) nativeToXV_measurable
      (μ := E.2.master (wholeQuery (toNNReal t) (P.position 0, P.velocity 0)))
  change _ = ∫⁻ z, (F ∘ enlargedTerminalPoint (P.time + t)) z ∂_
  rw [hm, hk]
  apply lintegral_congr
  intro w
  congr 1
  apply KineticPoint.ext
  · rfl
  · funext i
    exact congrArg w.2 (Subsingleton.elim i 0)
  · funext i
    exact congrArg w.1 (Subsingleton.elim i 0)

/-- Time autonomy identifies an absolute native query with the scalar elapsed kernel. -/
theorem enlargedFullSpace_native_terminal_integral (P : Point) (b : ℝ) (hb : P.time ≤ b)
    (F : Point → ℝ) (hF : Measurable F) :
    (∫ w, F ⟨b, w.2, w.1⟩
      ∂(fullSpaceEvolution hH hLE hlam hLam A).2.master
        (wholeSpaceQuery P.time b hb P.velocity P.position)) =
      ∫ z, F (enlargedTerminalPoint b z)
        ∂kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal (b - P.time))
          (P.position 0, P.velocity 0) := by
  let E := fullSpaceEvolution hH hLE hlam hLam A
  let q := wholeSpaceQuery P.time b hb P.velocity P.position
  have hq : autonomousQueryShift (-P.time) q =
      wholeQuery (toNNReal (b - P.time)) (P.position 0, P.velocity 0) := by
    apply Subtype.ext
    dsimp [autonomousQueryShift, q, wholeQuery, wholeSpaceQuery]
    rw [max_eq_left (sub_nonneg.mpr hb)]
    have hx : (fun _ : Fin 1 => P.position 0) = P.position := by
      funext i
      exact congrArg P.position (Subsingleton.elim 0 i)
    have hv : (fun _ : Fin 1 => P.velocity 0) = P.velocity := by
      funext i
      exact congrArg P.velocity (Subsingleton.elim 0 i)
    rw [hx, hv]
    congr 1
    ring
  have hk := fullspace_kernel_timeShift A E
    (fullSpaceEvolution_spec hH hLE hlam hLam A) (-P.time) q
  rw [hq] at hk
  change (∫ w, F ⟨b, w.2, w.1⟩ ∂E.2.master q) =
    ∫ z, F (enlargedTerminalPoint b z)
      ∂(E.2.master (wholeQuery (toNNReal (b - P.time))
        (P.position 0, P.velocity 0))).map nativeToXV
  have hm := integral_map nativeToXV_measurable.aemeasurable
    (hF.comp (enlargedTerminalPoint_measurable b)).aestronglyMeasurable
      (μ := E.2.master (wholeQuery (toNNReal (b - P.time)) (P.position 0, P.velocity 0)))
  change _ = ∫ z, (F ∘ enlargedTerminalPoint b) z ∂_
  rw [hm, hk]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  change F ⟨b, w.2, w.1⟩ = F (enlargedTerminalPoint b (nativeToXV w))
  congr 1
  apply KineticPoint.ext
  · rfl
  · funext i
    exact congrArg w.2 (Subsingleton.elim i 0)
  · funext i
    exact congrArg w.1 (Subsingleton.elim i 0)

/-- Every killed strip occupation is dominated by the full-space physical occupation. -/
theorem enlarged_stripGreen_le_fullspace (H : Interval) (P : Point) (T : ℝ) (hT : 0 < T)
    (hv : P.velocity 0 ∈ H.carrier) :
    stripGreen hH hLE hlam hLam A H (P.time + T)
      ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩ ≤
      enlargedFullSpaceOccupation hH hLE hlam hLam A P T := by
  let e : StripPole H ((P.time + T : ℝ) : WithTop ℝ) :=
    ⟨P, WithTop.coe_lt_coe.mpr (by linarith), hv⟩
  let E := fullSpaceEvolution hH hLE hlam hLam A
  have hmono := strip_kernel_le_fullspace hH hLE hlam hLam A E
    (fullSpaceEvolution_spec hH hLE hlam hLam A) H
    (stripEvolution hH hLE hlam hLam A H) (stripEvolution_spec hH hLE hlam hLam A H)
  apply Measure.le_iff.mpr
  intro B hB
  let F : Point → ℝ≥0∞ := B.indicator 1
  have hF : Measurable F := measurable_one.indicator hB
  rw [← lintegral_indicator_one hB, ← lintegral_indicator_one hB]
  change (∫⁻ p, F p ∂stripGreen hH hLE hlam hLam A H (P.time + T) e) ≤
    ∫⁻ p, F p ∂enlargedFullSpaceOccupation hH hLE hlam hLam A P T
  rw [stripGreen_lintegral hH hLE hlam hLam A H (P.time + T) e F hF,
    enlargedFullSpaceOccupation_elapsed_lintegral hH hLE hlam hLam A P T hT F hF]
  have hh : stripHorizon ((P.time + T : ℝ) : WithTop ℝ) P.time = ENNReal.ofReal T := by
    simp [stripHorizon]
  let K := (stripEvolution hH hLE hlam hLam A H).2
  let p := stripPoleState H ((P.time + T : ℝ) : WithTop ℝ) e
  change (∫⁻ t, ∫⁻ w, F (elapsedPhysicalPoint P.time (t, w))
    ∂K.master (elapsedQuery P.time p t)
    ∂elapsedVolume (stripHorizon ((P.time + T : ℝ) : WithTop ℝ) P.time)) ≤
      ∫⁻ t : ElapsedTime (ENNReal.ofReal T),
        ∫⁻ z, F (enlargedTerminalPoint (P.time + t.1) z)
          ∂kernelXV E (toNNReal t.1) (P.position 0, P.velocity 0)
          ∂elapsedVolume (ENNReal.ofReal T)
  rw [hh]
  apply lintegral_mono
  intro t
  have hm := hmono (elapsedQuery P.time (stripPoleState H (P.time + T) e) t)
  have hi := lintegral_mono' hm (f := fun w => F ⟨P.time + t.1, w.2, w.1⟩) le_rfl
  have hq : largeQueryOfSmall (strip_subset_fullspace H)
      (elapsedQuery P.time (stripPoleState H (P.time + T) e) t) =
      wholeSpaceQuery P.time (P.time + t.1) (by linarith [t.2.1]) P.velocity P.position := rfl
  rw [hq] at hi
  exact hi.trans_eq (enlargedFullSpace_native_elapsed_lintegral
    hH hLE hlam hLam A P t.1 t.2.1.le F hF)

/-- Every finite enlarged active sum is dominated by the actual full-space occupation. -/
theorem enlarged_active_occupation_le_fullspace (c : Clock) (J : Interval) (T : ℝ) (hT : 0 < T)
    (P : Point) (hv : P.velocity 0 ∈ J.carrier) (N : ℕ) :
    (∑ n ∈ Finset.range N,
      enlargedActivePiece hH hLE hlam hLam A c J P.time (P.time + T) P n) ≤
        enlargedFullSpaceOccupation hH hLE hlam hLam A P T := by
  classical
  have hP : P.time ≤ P.time ∧ P.time < P.time + T ∧ P.velocity 0 ∈ J.carrier :=
    ⟨le_rfl, by linarith, hv⟩
  have h := (enlarged_piece_domination hH hLE hlam hLam A c J P.time (P.time + T) P hP N).2
  apply (h.trans Measure.restrict_le_self).trans
  have hp : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) :=
    ⟨by linarith, by simpa only [Interval.toFiniteUnion_carrier] using hv⟩
  change (if h : P ∈ enlargedVisitPoleSet J.toFiniteUnion (P.time + T) then
    finiteUnionGreen hH hLE hlam hLam A J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, h⟩) else 0) ≤ _
  rw [dite_eq_left hp]
  unfold finiteUnionGreen
  exact enlarged_stripGreen_le_fullspace hH hLE hlam hLam A _ P T hT
    (finiteUnionComponentPole J.toFiniteUnion (P.time + T)
      (enlargedVisitPole _ _ ⟨P, hp⟩)).2.2

/-- Inserting time in scalar physical coordinates is measurable. -/
theorem measurable_enlargedTerminalPoint (b : ℝ) :
    Measurable (enlargedTerminalPoint b) := by
  exact (KineticPoint.measurable_equivProd_symm 1).comp
    (measurable_const.prodMk
      ((Measurable.of_eval fun _ => measurable_fst).prodMk
        (Measurable.of_eval fun _ => measurable_snd)))

/-- The physical spacetime map for elapsed occupation is measurable. -/
theorem measurable_enlargedOccupationPoint (P : Point) :
    Measurable (fun tz : ℝ × Z => enlargedTerminalPoint (P.time + tz.1) tz.2) := by
  exact (KineticPoint.measurable_equivProd_symm 1).comp
    ((measurable_const.add measurable_fst).prodMk
      ((Measurable.of_eval fun _ => measurable_fst.comp measurable_snd).prodMk
        (Measurable.of_eval fun _ => measurable_snd.comp measurable_snd)))

/-- Full-space terminal measures have mass at most one. -/
theorem enlargedFullSpaceTerminal_mass_le_one (P : Point) (b : ℝ) :
    enlargedFullSpaceTerminal hH hLE hlam hLam A P b univ ≤ 1 := by
  change ((kernelXV (fullSpaceEvolution hH hLE hlam hLam A) (toNNReal (b - P.time))
    (P.position 0, P.velocity 0)).map (enlargedTerminalPoint b)) univ ≤ 1
  rw [Measure.map_apply (measurable_enlargedTerminalPoint b)
    MeasurableSet.univ, preimage_univ]
  exact kernelXV_mass_le_one _ _ _

/-- Full-space occupation of a physical velocity band is its elapsed probability integral. -/
theorem enlargedFullSpaceOccupation_band_eq (P : Point) (T r : ℝ) :
    enlargedFullSpaceOccupation hH hLE hlam hLam A P T {p | |p.velocity 0| ≤ 3 * r} =
      ∫⁻ t in Ioc 0 T, kernelXV (fullSpaceEvolution hH hLE hlam hLam A)
        (toNNReal t) (P.position 0, P.velocity 0) {w | |w.2| ≤ 3 * r} := by
  have hB : MeasurableSet {p : Point | |p.velocity 0| ≤ 3 * r} :=
    measurableSet_le (continuous_abs.measurable.comp
      ((continuous_apply 0).comp continuous_velocity).measurable) measurable_const
  change (((volume.restrict (Ioc 0 T)) ⊗ₘ
    physicalElapsedKernel (fullSpaceEvolution hH hLE hlam hLam A)
      (P.position 0, P.velocity 0)).map
        (fun tz => enlargedTerminalPoint (P.time + tz.1) tz.2)) _ = _
  rw [Measure.map_apply (measurable_enlargedOccupationPoint P) hB,
    Measure.compProd_apply (hB.preimage (measurable_enlargedOccupationPoint P))]
  rfl

/-- The source velocity occupation bound is independent of the outer waiting interval. -/
theorem enlargedFullSpaceOccupation_band_le (P : Point) (T r : ℝ)
    (hT : 0 < T) (hr : 0 < r) :
    enlargedFullSpaceOccupation hH hLE hlam hLam A P T {p | |p.velocity 0| ≤ 3 * r} ≤
      ENNReal.ofReal ((64 * r / lam) * sqrt (2 * Lam * T)) := by
  rw [enlargedFullSpaceOccupation_band_eq]
  simp_rw [← velocityBandProbability_eq_kernelXV]
  rw [← restrict_Ioo_eq_restrict_Ioc,
    ← velocityGreenRaw_band_eq_lintegral _ hT]
  exact velocityGreenRaw_band_mass_le hH hlam hLam A _
    (fullSpaceEvolution_spec hH hLE hlam hLam A) hr hT _

/-- The closed entrance interval lies strictly inside the active interval. -/
theorem enlarged_closedEntrance_subset_active (c : Clock) :
    closure c.entrance ⊆ c.active := by
  intro v hv
  rw [Clock.entrance, closure_Ioo (by linarith [c.positive])] at hv
  change c.vbar - 3 * c.r / 4 < v ∧ v < c.vbar + 3 * c.r / 4
  constructor <;> linarith [hv.1, hv.2, c.positive]

/-- Every canonical entrance lies between the initial time and the horizon. -/
theorem enlargedVisitEntrance_ae_support (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T) (n : ℕ) :
    ∀ᵐ p ∂enlargedVisitEntrance hH hLE hlam hLam A c J s T P n,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance := by
  cases n with
  | zero =>
    unfold enlargedVisitEntrance visitGamma visitInitial
    split
    · rename_i hv
      apply (ae_dirac_iff ?_).mpr
      · exact ⟨hs, hT, hv⟩
      · exact (isClosed_le continuous_const continuous_time).measurableSet.inter
          ((isOpen_lt continuous_time continuous_const).measurableSet.inter
            (isClosed_closure.measurableSet.preimage
              ((continuous_apply 0).comp continuous_velocity).measurable))
    · exact (ae_restrict_mem
        (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
          (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)
  | succ n =>
    exact (ae_restrict_mem
      (measurableSet_visitBoundary s T (visitEntranceInterval c) J)).mono
        (fun _ hp => ⟨hp.1.le, hp.2.1, frontier_subset_closure hp.2.2.1⟩)

/-- The canonical counting measure has the same time and entrance support as its pieces. -/
theorem enlargedVisitStarts_ae_support (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T) :
    ∀ᵐ p ∂enlargedVisitStarts hH hLE hlam hLam A c J s T P,
      s ≤ p.time ∧ p.time < T ∧ p.velocity 0 ∈ closure c.entrance :=
  Measure.ae_sum_iff.mpr fun n =>
    enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n

/-- The enlarged active-pole carrier includes almost every actual entrance. -/
theorem enlargedVisitEntrance_ae_activePole (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) (n : ℕ) :
    ∀ᵐ p ∂enlargedVisitEntrance hH hLE hlam hLam A c J s T P n,
      p ∈ enlargedVisitPoleSet (visitActiveUnion c J) T := by
  apply (enlargedVisitEntrance_ae_support hH hLE hlam hLam A c J s T P hs hT n).mono
  intro p hp
  refine ⟨hp.2.1, ?_⟩
  rw [visitActiveUnion_carrier]
  have hv := enlarged_closedEntrance_subset_active c hp.2.2
  exact ⟨hv, hJ (subset_closure hv)⟩

/-- A supported exit mixture stays strictly later than a common lower pole bound. -/
theorem enlargedExitMixture_ae_time_gt_lower (H : FiniteIntervalUnion) (T L : ℝ)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, L ≤ p.time) :
    ∀ᵐ q ∂(enlargedVisitExitKernel hH hLE hlam hLam A H T ∘ₘ mu), L < q.time := by
  apply Measure.ae_comp_of_ae_ae
    (isOpen_lt continuous_const continuous_time).measurableSet
  filter_upwards [hmu] with p hp
  exact (enlargedVisitExitKernel_ae_time_gt hH hLE hlam hLam A H T p).mono
    fun q hq => hp.trans_lt hq

/-- Below a supported exit time, changing the named observation lower bound changes no face. -/
theorem enlargedBoundary_restrict_lower_eq (I J : Interval) (s L T : ℝ) (hs : s ≤ L)
    (mu : Measure Point) (hmu : ∀ᵐ p ∂mu, L < p.time) :
    mu.restrict (visitBoundary s T I J) = mu.restrict (visitBoundary L T I J) := by
  apply Measure.restrict_congr_set
  filter_upwards [hmu] with p hp
  have hsp := hs.trans_lt hp
  simp only [visitBoundary, mem_ofPred_eq, hsp, hp, true_and]

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
