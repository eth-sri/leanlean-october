module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.ConeSupportOrder
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import HypoellipticAleksandrov.KineticAleksandrov.Maximum.ComparisonMaximum
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundaryFunctional
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
import HypoellipticAleksandrov.KineticAleksandrov.Scaling.Fourier
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.StraightenedCoefficients
import Mathlib.Topology.TietzeExtension

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.LocalA
open PDE
open Parabolic Set

variable {d : ℕ}

section
open Filter MeasureTheory SectionTwo
open scoped Topology
/-- Compact ambient cutoffs expanding to every physical point. -/
def coneAmbientBump (d n : ℕ) : ContDiffBump (0 : ℝ × Vec d × Vec d) :=
  ⟨(n : ℝ) + 1, 2 * ((n : ℝ) + 1), by positivity, by
    have hn : 0 < (n : ℝ) + 1 := by positivity
    linarith only [hn]⟩

/-- The ambient cutoff is eventually one at every fixed point. -/
theorem coneAmbientBump_tendsto (d : ℕ) (P : KineticPoint d) :
    Tendsto (fun n => coneAmbientBump d n ((KineticPoint.equivProd d) P)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (‖(KineticPoint.equivProd d) P‖ : ℝ)] with n hn
  symm
  apply (coneAmbientBump d n).one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hn.trans (le_add_of_nonneg_right zero_le_one)

section
variable {d : ℕ}

/-- A genuine smooth compact physical probe detecting the positive affine half-space. -/
def coneCompactProbe (α : ℝ) (e : Vec d) (γ : ℝ) (n : ℕ)
    (P : KineticPoint d) : ℝ :=
  expNegInvGlue (coneCoordinate α e γ P) *
    coneAmbientBump d n ((KineticPoint.equivProd d) P)

/-- The cutoff probe retains exactly the prescribed ambient smoothness. -/
theorem coneCompactProbe_smooth (α : ℝ) (e : Vec d) (γ : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (coneCompactProbe α e γ n ∘ (KineticPoint.equivProd d).symm) := by
  have hs := (coneProbe_smooth α e γ).mul (coneAmbientBump d n).contDiff
  simpa using! hs

/-- Its support is compact in the actual physical carrier. -/
theorem coneCompactProbe_compact (α : ℝ) (e : Vec d) (γ : ℝ) (n : ℕ) :
    HasCompactSupport (coneCompactProbe α e γ n) :=
  ((coneAmbientBump d n).hasCompactSupport.comp_homeomorph
    (KineticPoint.homeomorphProd d)).mul_left

/-- Every compact probe is nonnegative and below the bounded transition. -/
theorem coneCompactProbe_bounds (α : ℝ) (e : Vec d) (γ : ℝ)
    (n : ℕ) (P : KineticPoint d) :
    0 ≤ coneCompactProbe α e γ n P ∧
      coneCompactProbe α e γ n P ≤ expNegInvGlue (coneCoordinate α e γ P) := by
  exact ⟨mul_nonneg (expNegInvGlue.nonneg _) (coneAmbientBump d n).nonneg,
    mul_le_of_le_one_right (expNegInvGlue.nonneg _) (coneAmbientBump d n).le_one⟩

end

/-- Nonpositive directional speed forces the actual exit measure onto its closed half-space. -/
theorem ballExitRaw_directional_cone
    (hH : HormanderHypoellipticityStatement)
    (hLE : LiebermanEllipsoidDirichletStatement)
    {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})
    (α : ℝ) (e : Vec d) (γ : ℝ)
    (hP : coneCoordinate α e γ P.1 = 0)
    (hdir : ∀ w ∈ euclideanBall v₀ R, α + vecDot w e ≤ 0) :
    ∀ᵐ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T,
      coneCoordinate α e γ Q ≤ 0 := by
  let μ := ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T
  let χ := expNegInvGlue ∘ coneCoordinate α e γ
  have hχc := boundary_probe_continuous χ (coneProbe_smooth α e γ)
  have hi (n : ℕ) : (∫ Q, coneCompactProbe α e γ n Q ∂μ) = 0 := by
    have hspec := (ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.2
      _ (coneCompactProbe_smooth α e γ n) (coneCompactProbe_compact α e γ n)
    have hb := cone_boundarySolution_le_supersolution hH hLE hd hlam hLam B hB v₀ hR
      P.1.time T.1 T.2 (coneCompactProbe α e γ n) χ
      (coneCompactProbe_smooth α e γ n) (coneCompactProbe_compact α e γ n)
      (coneProbe_smooth α e γ) ⟨1, fun Q _ => by
        change |expNegInvGlue (coneCoordinate α e γ Q)| ≤ 1
        rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
        exact (coneProbe_transition_bound _).2⟩
      (fun Q hQ => coneProbe_operator_nonpos B α e γ Q (hdir Q.velocity hQ.2.2))
      (fun Q _ => (coneCompactProbe_bounds α e γ n Q).2)
      P.1 ⟨le_rfl, T.2.le, subset_closure P.2⟩
    have hz : χ P.1 = 0 := by
      change expNegInvGlue (coneCoordinate α e γ P.1) = 0
      rw [hP, expNegInvGlue.zero]
    refine le_antisymm ?_ (integral_nonneg (fun Q => (coneCompactProbe_bounds α e γ n Q).1))
    exact hspec.trans_le (hz ▸ hb)
  have ht : Tendsto (fun n => ∫ Q, coneCompactProbe α e γ n Q ∂μ) atTop
      (𝓝 (∫ Q, χ Q ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    · intro n
      exact (boundary_probe_continuous _ (coneCompactProbe_smooth α e γ n)).measurable
        |>.aestronglyMeasurable
    · exact integrable_const _
    · intro n
      apply Eventually.of_forall
      intro Q
      rw [Real.norm_eq_abs, abs_of_nonneg (coneCompactProbe_bounds α e γ n Q).1]
      exact (coneCompactProbe_bounds α e γ n Q).2.trans (coneProbe_transition_bound _).2
    · exact Eventually.of_forall (fun Q => by
        simpa only [coneCompactProbe, χ, Function.comp_apply, mul_one] using
          (coneAmbientBump_tendsto d Q).const_mul
            (expNegInvGlue (coneCoordinate α e γ Q)))
  have hint : Integrable χ μ := Integrable.mono' (integrable_const (1 : ℝ))
    hχc.measurable.aestronglyMeasurable (Eventually.of_forall (fun Q => by
      change |expNegInvGlue (coneCoordinate α e γ Q)| ≤ 1
      rw [abs_of_nonneg (expNegInvGlue.nonneg _)]
      exact (coneProbe_transition_bound _).2))
  have hz := tendsto_nhds_unique ht
    (by simpa only [hi] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ))
      atTop (𝓝 0)))
  have hae := (integral_eq_zero_iff_of_nonneg (fun Q => expNegInvGlue.nonneg _) hint).mp hz
  filter_upwards [hae] with Q hQ
  by_contra hn
  exact (ne_of_gt (expNegInvGlue.pos_of_pos (not_le.mp hn))) hQ
end

section
open MeasureTheory Filter
open scoped Topology
section
variable {d : ℕ}

/-- The Euclidean ball controls every directional transport speed. -/
theorem cone_directional_speed (e v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (w : Vec d) (hw : w ∈ euclideanBall v₀ R) :
    -(vecEuclideanNorm e * R) - vecDot e v₀ + vecDot w e ≤ 0 := by
  have hv := (mem_euclideanBall_iff_vecEuclideanNorm_lt hR).mp hw
  have hd := (le_abs_self (vecDot e (w - v₀))).trans
    (abs_vecDot_le_vecEuclideanNorm_mul e (w - v₀))
  have hb := mul_le_mul_of_nonneg_left hv.le (vecEuclideanNorm_nonneg e)
  rw [Scaling.vecDot_sub_right] at hd
  rw [vecDot_comm w e]
  linarith

/-- The chosen affine coordinate is exactly a centered directional cone defect. -/
theorem coneCoordinate_centered (P Q : KineticPoint d)
    (e v₀ : Vec d) (R : ℝ) :
    coneCoordinate (-(vecEuclideanNorm e * R) - vecDot e v₀) e
      (-(-(vecEuclideanNorm e * R) - vecDot e v₀) * P.time -
        vecDot e P.position) Q =
      vecDot e (Q.position - P.position - (Q.time - P.time) • v₀) -
        vecEuclideanNorm e * (R * (Q.time - P.time)) := by
  rw [coneCoordinate, Scaling.vecDot_sub_right, Scaling.vecDot_sub_right,
    Scaling.vecDot_smul_right]
  ring

/-- Countably many dense directions upgrade almost-everywhere directional bounds to a norm bound. -/
theorem cone_norm_of_directional_ae (μ : Measure (KineticPoint d))
    (P : KineticPoint d) (v₀ : Vec d) (R : ℝ) (hR : 0 ≤ R)
    (ht : ∀ᵐ Q ∂μ, P.time ≤ Q.time)
    (hd : ∀ e : Vec d, ∀ᵐ Q ∂μ,
      vecDot e (Q.position - P.position - (Q.time - P.time) • v₀) ≤
        vecEuclideanNorm e * (R * (Q.time - P.time))) :
    ∀ᵐ Q ∂μ, vecEuclideanNorm
      (Q.position - P.position - (Q.time - P.time) • v₀) ≤ R * (Q.time - P.time) := by
  obtain ⟨D, hc, hD⟩ := TopologicalSpace.exists_countable_dense (Vec d)
  let : Countable D := hc.to_subtype
  have ha : ∀ᵐ Q ∂μ, ∀ e : D,
      vecDot e.1 (Q.position - P.position - (Q.time - P.time) • v₀) ≤
        vecEuclideanNorm e.1 * (R * (Q.time - P.time)) :=
    ae_all_iff.mpr (fun e => hd e.1)
  filter_upwards [ha, ht] with Q hQ hqt
  let y := Q.position - P.position - (Q.time - P.time) • v₀
  have hl : ∀ e ∈ closure D, vecDot e y ≤
      vecEuclideanNorm e * (R * (Q.time - P.time)) :=
    le_on_closure (fun e he => hQ ⟨e, he⟩)
      (by unfold vecDot; fun_prop)
      (continuous_vecEuclideanNorm.mul continuous_const).continuousOn
  have hy := hl y (by rw [hD.closure_eq]; exact mem_univ y)
  rw [← vecNormSq, ← vecEuclideanNorm_sq, pow_two] at hy
  by_cases hz : vecEuclideanNorm y = 0
  · rw [hz]
    exact mul_nonneg hR (sub_nonneg.mpr hqt)
  · exact le_of_mul_le_mul_left hy
      (lt_of_le_of_ne (vecEuclideanNorm_nonneg y) (Ne.symm hz))
end

end

section
open MeasureTheory Filter SectionTwo
variable (hH : HormanderHypoellipticityStatement)
  (hLE : LiebermanEllipsoidDirichletStatement)
  {d : ℕ} (hd : 1 ≤ d) {lam Lam : ℝ}
  (hlam : 0 < lam) (hLam : lam ≤ Lam)
  (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
  (v₀ : Vec d) {R : ℝ} (hR : 0 < R)

section
variable (P : LocalBallStart v₀ R) (T : {t : ℝ // P.1.time < t})

/-- The actual ambient exit measure lies on the prescribed terminal/lateral trace. -/
theorem ballExitRaw_ae_trace :
    ∀ᵐ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T,
      Q ∈ localTrace P.1.time T.1 v₀ R := by
  rw [ae_iff]
  exact (ballExitRaw_spec hH hLE hd hlam hLam B hB v₀ hR P T).2.1

/-- Both time endpoints and the full centered Euclidean cone hold almost everywhere. -/
theorem ballExitRaw_cone :
    ∀ᵐ Q ∂ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T,
      P.1.time ≤ Q.time ∧ Q.time ≤ T.1 ∧
      vecEuclideanNorm (Q.position - P.1.position - (Q.time - P.1.time) • v₀) ≤
        R * (Q.time - P.1.time) := by
  have htr := ballExitRaw_ae_trace hH hLE hd hlam hLam B hB v₀ hR P T
  have ht := htr.mono (fun Q hQ => (localTrace_subset_closed T.2.le v₀ R hQ).1)
  have hcone := cone_norm_of_directional_ae
    (ballExitRaw hH hLE hd hlam hLam B hB v₀ hR P T) P.1 v₀ R hR.le ht (fun e => by
      have he := ballExitRaw_directional_cone hH hLE hd hlam hLam B hB v₀ hR P T
        (-(vecEuclideanNorm e * R) - vecDot e v₀) e
        (-(-(vecEuclideanNorm e * R) - vecDot e v₀) * P.1.time -
          vecDot e P.1.position)
        (by unfold coneCoordinate; ring) (cone_directional_speed e v₀ hR)
      filter_upwards [he] with Q hQ
      rw [coneCoordinate_centered] at hQ
      exact sub_nonpos.mp hQ)
  filter_upwards [htr, hcone] with Q hQ hQc
  exact ⟨(localTrace_subset_closed T.2.le v₀ R hQ).1,
    (localTrace_subset_closed T.2.le v₀ R hQ).2.1, hQc⟩

/-- The canonical exit-coordinate measure has the source's exact Euclidean cone support. -/
theorem ballExit_cone :
    ∀ᵐ z ∂ballExit hH hLE hd hlam hLam B hB v₀ hR P T,
      P.1.time ≤ z.2.1 ∧ z.2.1 ≤ T.1 ∧
      vecEuclideanNorm z.1 ≤ R * (z.2.1 - P.1.time) := by
  unfold ballExit
  apply ae_map_iff (continuous_exitCoordinates P.1 v₀).measurable.aemeasurable
    (by
      exact ((isClosed_le continuous_const continuous_snd.fst).inter
        ((isClosed_le continuous_snd.fst continuous_const).inter
          (isClosed_le (continuous_vecEuclideanNorm.comp continuous_fst)
            (continuous_const.mul (continuous_snd.fst.sub continuous_const))))).measurableSet)
    |>.mpr
  exact ballExitRaw_cone hH hLE hd hlam hLam B hB v₀ hR P T
end

end

section
variable {d : ℕ} (Z₀ P Q : KineticPoint d)

/-- Centered positions add along a cone displacement without changing the center velocity. -/
theorem relativePosition_cone_add :
    relativePosition Z₀ Q = relativePosition Z₀ P +
      (Q.position - P.position - (Q.time - P.time) • Z₀.velocity) := by
  ext i
  simp only [relativePosition, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The reached cone has the source's exact strict time and position margins. -/
theorem local_cone_margins
    {R : ℝ} (hR : 0 < R)
    (hP : P ∈ forwardCylinder Z₀ (3 * R / 4) (by positivity))
    (htlo : P.time ≤ Q.time) (hthi : Q.time ≤ P.time + R ^ 2 / 8)
    (hcone : vecEuclideanNorm
      (Q.position - P.position - (Q.time - P.time) • Z₀.velocity) ≤
        R * (Q.time - P.time)) :
    Z₀.time < Q.time ∧ Q.time < Z₀.time + (9 / 16 + 1 / 8 : ℝ) * R ^ 2 ∧
      vecEuclideanNorm (relativePosition Z₀ Q) <
        (27 / 64 + 1 / 8 : ℝ) * R ^ 3 := by
  have hp := (mem_forwardCylinder_iff Z₀ P _ (by positivity)).mp hP
  have hx := (mem_euclideanBall_iff_vecEuclideanNorm_lt
    (pow_pos (by positivity : 0 < 3 * R / 4) 3)).mp hp.2.2.2
  simp only [sub_zero] at hx
  refine ⟨hp.1.trans_le htlo, ?_, ?_⟩
  · nlinarith only [hp.2.1, hthi]
  · rw [relativePosition_cone_add Z₀ P Q]
    have hΔ : Q.time - P.time ≤ R ^ 2 / 8 := by linarith only [hthi]
    have hc := hcone.trans (mul_le_mul_of_nonneg_left hΔ hR.le)
    have hn := vecEuclideanNorm_add_le (relativePosition Z₀ P)
      (Q.position - P.position - (Q.time - P.time) • Z₀.velocity)
    nlinarith

end

/-- A smooth compact position cutoff can be chosen between literal Euclidean radii. -/
theorem exists_local_position_cutoff {R : ℝ} (hR : 0 < R) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ euclideanBall 0 (R ^ 3) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ euclideanClosedBall 0 ((3 / 4 : ℝ) * R ^ 3), χ x = 1 := by
  apply exists_smooth_bump_of_isCompact_subset_isOpen
    (isCompact_euclideanClosedBall 0 (by positivity))
    (isOpen_euclideanBall 0 (R ^ 3))
  exact euclideanClosedBall_subset_euclideanBall (by positivity)
    (by nlinarith only [pow_pos hR 3])

section
open MeasureTheory SectionTwo Evolution TheoremA
open scoped Topology
/-- A bounded-above smooth subsolution is ordered by its terminal and lateral traces. -/
theorem mass_boundedAbove_subsolution_comparison {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (a T : ℝ) (haT : a < T) (v₀ : Vec d) (R : ℝ)
    (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (he : ∀ P ∈ localStrip a T v₀ R,
      0 ≤ forwardKineticOperator (ofTimeVelocityCoefficient B) u P)
    (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (hb : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, u P ≤ M)
    (c : ℝ) (htr : ∀ P ∈ localTrace a T v₀ R, u P ≤ c) :
    ∀ P ∈ localClosedStrip a T v₀ R, u P ≤ c := by
  obtain ⟨M, hM⟩ := hb
  have hopen : ∀ P ∈ localStrip a T v₀ R, u P ≤ c := by
    intro P hP
    let s := (a + P.time) / 2
    have has : a < s := by dsimp [s]; linarith only [hP.1]
    have hsP : s < P.time := by dsimp [s]; linarith only [hP.1]
    have hmclosed : MapsTo sectionTwoPoint
        (movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localClosedStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.le.trans hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using hQ.2.2
    have hmactive : MapsTo sectionTwoPoint
        (movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T)
        (localStrip a T v₀ R) := by
      intro Q hQ
      refine ⟨has.trans_le hQ.1, hQ.2.1, ?_⟩
      simpa only [mem_movingDomain_iff, mem_translateSet_iff_sub_mem, sub_zero,
        sectionTwoPoint] using hQ.2.2
    have hreg (Q : KineticPoint d)
        (hQ : Q ∈ movingActiveSlab (euclideanBall v₀ R) (fun _ => 0) s T) :
        IsSliceRegularAt (u ∘ sectionTwoPoint) Q :=
      boundary_swapped_slice_regular (isOpen_localStrip a T v₀ R) hu Q (hmactive hQ)
    have hmax := growth_comparison (isOpen_euclideanBall v₀ R) continuous_const
      hB.1 (sectionTwoCoefficient_fullBounds lam Lam B hB).2.2
      (identityDrift_bounds d).1 (le_refl 0) zero_le_one
      (a := s) (T := T) (u := fun Q => u (sectionTwoPoint Q) - c)
      ⟨M + |c|, fun Q hQ => by
        have hbQ := hM _ (hmclosed hQ)
        have hcc := neg_le_abs c
        linarith only [hbQ, hcc]⟩
      ((hc.comp (continuous_sectionTwoPoint d).continuousOn hmclosed).sub continuousOn_const)
      (fun Q hQ => (hreg Q hQ).sub (IsSliceRegularAt.const c Q))
      (fun Q hQ => by
        change 0 ≤ viscousTransportedOperator (zIndependentCoefficient B) (identityDrift d) 0
          (fun Q => (u ∘ sectionTwoPoint) Q - (fun _ : KineticPoint d => c) Q) Q
        rw [viscousTransportedOperator_sub (hreg Q hQ) (IsSliceRegularAt.const c Q),
          viscousTransportedOperator_zero, viscousTransportedOperator_const]
        have hop := he _ (hmactive hQ)
        rw [forwardKineticOperator_eq_lop_identity] at hop
        change 0 ≤ transportedForwardOperator (zIndependentCoefficient B) (identityDrift d)
          (u ∘ sectionTwoPoint) Q at hop
        simpa only [sub_zero] using hop)
      (fun Q hQ hqt => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inl ⟨hqt, ?_⟩
        exact (hmclosed hQ).2.2)
      (fun Q hQ hqv => by
        apply sub_nonpos.mpr
        apply htr
        refine Or.inr ⟨(hmclosed hQ).1, (hmclosed hQ).2.1, ?_⟩
        simpa only [movingDomain, translateSet_zero, sectionTwoPoint] using hqv)
    have hQ : sectionTwoPoint P ∈
        movingClosedSlab (euclideanBall v₀ R) (fun _ => 0) s T := by
      refine ⟨hsP.le, hP.2.1.le, ?_⟩
      simpa only [mem_closure_movingDomain_iff, sub_zero, sectionTwoPoint] using
        subset_closure hP.2.2
    exact sub_nonpos.mp (hmax _ hQ)
  have hcl := le_on_closure hopen
    (by rwa [closure_localStrip haT]) continuousOn_const
  intro P hP
  exact hcl (by rwa [closure_localStrip haT])
end

section
open SectionTwo TheoremA Evolution
section
variable {d : ℕ} (Lam T : ℝ)

/-- The native growth barrier, expressed in the physical coordinate order. -/
def massGrowthBarrier (P : KineticPoint d) : ℝ :=
  growthBarrier (growthConstant d Lam (vecEuclideanNorm (identityDrift d 0)) 1) T
    (sectionTwoPoint P)

/-- Its physical product-coordinate representative is globally smooth. -/
theorem massGrowthBarrier_smooth :
    ContDiff ℝ (⊤ : ℕ∞) (massGrowthBarrier (d := d) Lam T ∘
      (KineticPoint.equivProd d).symm) := by
  unfold massGrowthBarrier growthBarrier radialSq sectionTwoPoint vecNormSq vecDot
  fun_prop

/-- The growth barrier is strictly positive on every physical point. -/
theorem massGrowthBarrier_pos (P : KineticPoint d) :
    0 < massGrowthBarrier Lam T P := growthBarrier_pos _ _ _

/-- The barrier dominates one and the physical position squared norm in the past. -/
theorem massGrowthBarrier_lower (P : KineticPoint d)
    (hP : P.time ≤ T) : 1 + vecNormSq P.position ≤ massGrowthBarrier Lam T P := by
  have hC : 0 ≤ growthConstant d Lam (vecEuclideanNorm (identityDrift d 0)) 1 := by
    have hb0 := vecEuclideanNorm_nonneg (identityDrift d 0)
    unfold growthConstant
    positivity
  have h := one_add_radialSq_le_growthBarrier hC (p := sectionTwoPoint P) hP
  have hv := vecNormSq_nonneg P.velocity
  dsimp only [radialSq, sectionTwoPoint] at h
  change 1 + vecNormSq P.position ≤
    growthBarrier (growthConstant d Lam (vecEuclideanNorm (identityDrift d 0)) 1) T
      (sectionTwoPoint P)
  dsimp only [sectionTwoPoint]
  linarith only [h, hv]

end

section
variable {d : ℕ}

/-- Smooth physical scalar factors commute with the actual operator. -/
theorem mass_forward_const_mul (B : CoefficientField d)
    {D : Set (KineticPoint d)} (hD : IsOpen D) (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' D)) (c : ℝ) (P : KineticPoint d) (hP : P ∈ D) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) (fun Q => c * u Q) P =
      c * forwardKineticOperator (ofTimeVelocityCoefficient B) u P := by
  have hr := boundary_swapped_slice_regular hD hu (sectionTwoPoint P) hP
  rw [forwardKineticOperator_eq_lop_identity B (fun Q => c * u Q),
    forwardKineticOperator_eq_lop_identity B u]
  simpa using!
    (viscousTransportedOperator_const_mul (B := zIndependentCoefficient B)
      (b := identityDrift d) (ε := 0) c hr)

/-- The actual smooth growth barrier is a physical supersolution. -/
theorem massGrowthBarrier_operator_nonpos {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (T : ℝ) (P : KineticPoint d) :
    forwardKineticOperator (ofTimeVelocityCoefficient B) (massGrowthBarrier Lam T) P ≤ 0 := by
  have h := viscousTransportedOperator_growthBarrier_le (ε := 0) zero_le_one
    (fun t y z => ((sectionTwoCoefficient_fullBounds lam Lam B hB).2.2 t y z).2)
    (identityDrift_bounds d).1 T (sectionTwoPoint P)
  rw [viscousTransportedOperator_zero] at h
  rw [forwardKineticOperator_eq_lop_identity]
  exact h.trans (neg_nonpos.mpr (growthBarrier_pos _ _ _).le)

/-- Weighted trace error propagates to the full closed strip, including its initial face. -/
theorem mass_weighted_trace_bound {lam Lam : ℝ}
    (B : CoefficientField d) (hB : IsSectionTwoCoefficient lam Lam B)
    (a T : ℝ) (haT : a < T) (v₀ : Vec d) (R : ℝ)
    (u : KineticPoint d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (u ∘ (KineticPoint.equivProd d).symm)
      ((KineticPoint.equivProd d) '' localStrip a T v₀ R))
    (he : ∀ P ∈ localStrip a T v₀ R,
      forwardKineticOperator (ofTimeVelocityCoefficient B) u P = 0)
    (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (hb : ∃ M : ℝ, ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (ε : ℝ) (hε : 0 ≤ ε)
    (htr : ∀ P ∈ localTrace a T v₀ R, u P ≤ ε * massGrowthBarrier Lam T P) :
    ∀ P ∈ localClosedStrip a T v₀ R, u P ≤ ε * massGrowthBarrier Lam T P := by
  let G := massGrowthBarrier (d := d) Lam T
  have hGs := massGrowthBarrier_smooth (d := d) Lam T
  have hmul : ContDiff ℝ (⊤ : ℕ∞)
      ((fun P => ε * G P) ∘ (KineticPoint.equivProd d).symm) := contDiff_const.mul hGs
  obtain ⟨M, hM⟩ := hb
  have hm := mass_boundedAbove_subsolution_comparison B hB a T haT v₀ R
    (fun P => u P - ε * G P) (hu.sub hmul.contDiffOn) (fun P hP => by
      rw [cone_forward_sub B (isOpen_localStrip a T v₀ R) u (fun Q => ε * G Q)
        hu hmul.contDiffOn P hP, he P hP,
        mass_forward_const_mul B (isOpen_localStrip a T v₀ R) G hGs.contDiffOn ε P hP]
      exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hε
        (massGrowthBarrier_operator_nonpos B hB T P)))
    (hc.sub (continuousOn_const.mul (boundary_probe_continuous G hGs).continuousOn))
    ⟨M, fun P hP => (sub_le_self _ (mul_nonneg hε (massGrowthBarrier_pos Lam T P).le)).trans
      (le_of_abs_le (hM P hP))⟩ 0 (fun P hP => sub_nonpos.mpr (htr P hP))
  intro P hP
  exact sub_nonpos.mp (hm P hP)
end

end

section
open MeasureTheory Topology
open scoped CompactlySupported
/-- Bounded continuous closed-strip data have smooth compact trace approximations. -/
theorem exists_mass_trace_probe (a T : ℝ) (v₀ : Vec d) {R : ℝ} (hR : 0 < R)
    (u : KineticPoint d → ℝ) (hc : ContinuousOn u (localClosedStrip a T v₀ R))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (L ε : ℝ) (hε : 0 < ε) :
    ∃ F : boundaryProbeSubmodule d,
      (∀ P, |boundaryProbePhysical F P| ≤ M + ε) ∧
      ∀ P ∈ localClosedStrip a T v₀ R, ‖P.position‖ ≤ L →
        |boundaryProbePhysical F P - u P| ≤ ε := by
  let D := localClosedStrip a T v₀ R
  let f : BoundedContinuousFunction D ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun P => u P.1) (continuousOn_iff_continuous_domRestrict.mp hc) M
      (fun P => by rw [Real.norm_eq_abs]; exact hb P.1 P.2)
  let H := KineticPoint.homeomorphProd d
  let j : D → ℝ × Vec d × Vec d := fun P => H P.1
  have hj := H.isClosedEmbedding.comp
    (isClosed_localClosedStrip a T v₀ R).isClosedEmbedding_subtypeVal
  obtain ⟨G, hGb, hG⟩ :=
    BoundedContinuousFunction.exists_extension_forall_mem_Icc_of_isClosedEmbedding f
      (fun P => abs_le.mp (hb P.1 P.2)) (by linarith only [hM]) hj
  let K := Icc a T ×ˢ (Metric.closedBall (0 : Vec d) L ×ˢ euclideanClosedBall v₀ R)
  have hK : IsCompact K := isCompact_Icc.prod
    ((ProperSpace.isCompact_closedBall 0 L).prod (isCompact_euclideanClosedBall v₀ hR.le))
  obtain ⟨χ, hχ, hcc, _, hcb, hone⟩ :=
    exists_smooth_bump_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ _)
  let g : C_c(ℝ × Vec d × Vec d, ℝ) :=
    ⟨⟨fun x => χ x * G x, hχ.continuous.mul G.continuous⟩, hcc.mul_right⟩
  obtain ⟨s, hs, hclose⟩ := exists_smooth_compact_probe_close g ε hε
  let F : boundaryProbeSubmodule d := ⟨s, hs, s.hasCompactSupport⟩
  have hg (x) : |g x| ≤ M := by
    change |χ x * G x| ≤ M
    rw [abs_mul, abs_of_nonneg (hcb x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hcb x).2).trans (abs_le.mpr (hGb x))
  refine ⟨F, ?_, ?_⟩
  · intro P
    have hh := (abs_add_le (s (H P) - g (H P)) (g (H P))).trans
      (add_le_add (hclose _) (hg _))
    rw [sub_add_cancel] at hh
    exact hh.trans_eq (add_comm ε M)
  · intro P hP hL
    have hv :=
      (closure_minimal (euclideanBall_subset_euclideanClosedBall v₀ R)
        (isClosed_euclideanClosedBall v₀ R)) hP.2.2
    have hpK : H P ∈ K := ⟨⟨hP.1, hP.2.1⟩,
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using! hL), hv⟩
    have hGj : G (H P) = u P := congrFun hG ⟨P, hP⟩
    have hgp : g (H P) = u P := by
      change χ (H P) * G (H P) = u P
      rw [hone _ hpK, one_mul, hGj]
    have hh := hclose (H P)
    rw [hgp] at hh
    exact hh
end

/-- The growth barrier dominates the squared supremum norm used only for compact exhaustion. -/
theorem massGrowthBarrier_norm_lower (Lam T : ℝ) (P : KineticPoint d)
    (hP : P.time ≤ T) : ‖P.position‖ ^ 2 ≤ massGrowthBarrier Lam T P := by
  have hn := sq_le_sq₀ (norm_nonneg P.position) (vecEuclideanNorm_nonneg P.position)
    |>.mpr (norm_le_vecEuclideanNorm P.position)
  rw [vecEuclideanNorm_sq] at hn
  exact hn.trans ((le_add_of_nonneg_left zero_le_one).trans
    (massGrowthBarrier_lower Lam T P hP))

/-- A sufficiently large compact aperture turns a bounded approximation into weighted error. -/
theorem mass_trace_probe_weighted (Lam a T : ℝ) (v₀ : Vec d) (R : ℝ)
    (u φ : KineticPoint d → ℝ) (M L ε : ℝ) (hε : 0 ≤ ε)
    (hb : ∀ P ∈ localClosedStrip a T v₀ R, |u P| ≤ M)
    (hφ : ∀ P, |φ P| ≤ M + ε)
    (hclose : ∀ P ∈ localClosedStrip a T v₀ R, ‖P.position‖ ≤ L → |φ P - u P| ≤ ε)
    (hL : 0 ≤ L) (hsize : 2 * M + ε ≤ ε * L ^ 2) :
    ∀ P ∈ localClosedStrip a T v₀ R,
      |φ P - u P| ≤ ε * massGrowthBarrier Lam T P := by
  intro P hP
  by_cases hp : ‖P.position‖ ≤ L
  · exact (hclose P hP hp).trans (le_mul_of_one_le_right hε
      ((le_add_of_nonneg_right (vecNormSq_nonneg P.position)).trans
        (massGrowthBarrier_lower Lam T P hP.2.1)))
  · have hlp : L ^ 2 ≤ ‖P.position‖ ^ 2 :=
      (sq_le_sq₀ hL (norm_nonneg _)).mpr (not_le.mp hp).le
    exact ((abs_sub (φ P) (u P)).trans (add_le_add (hφ P) (hb P hP))).trans
      ((by linarith only [hsize] : M + ε + M ≤ ε * L ^ 2).trans
        (mul_le_mul_of_nonneg_left (hlp.trans (massGrowthBarrier_norm_lower Lam T P hP.2.1))
          hε))

/-- A concrete growing aperture meets the weighted-error size requirement. -/
theorem mass_aperture_size (M : ℝ) (hM : 0 ≤ M) (n : ℕ) :
    let ε := 1 / ((n : ℝ) + 1)
    let L := (2 * M + 1) * ((n : ℝ) + 1) + 1 + (n : ℝ)
    0 < ε ∧ ε ≤ 1 ∧ 0 ≤ L ∧ (n : ℝ) ≤ L ∧ 2 * M + ε ≤ ε * L ^ 2 := by
  dsimp only
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have he := one_div_pos.mpr hp
  have he1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hp).mpr (by linarith only [hn])
  let L := (2 * M + 1) * ((n : ℝ) + 1) + 1 + (n : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; nlinarith only [hn, hM]
  have hnL : (n : ℝ) ≤ L := by dsimp only [L]; nlinarith only [hn, hM]
  have hsz : (2 * M + 1) * ((n : ℝ) + 1) ≤ L := by
    linarith only [hn]
  have hsq : L ≤ L ^ 2 := by nlinarith only [hL]
  have hsz' : 2 * M + 1 ≤ (1 / ((n : ℝ) + 1)) * L := by
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hp).mpr hsz
  refine ⟨he, he1, (by linarith only [hL]), hnL, ?_⟩
  have hsmall : 2 * M + 1 / ((n : ℝ) + 1) ≤ 2 * M + 1 := by
    linarith only [he1]
  exact hsmall.trans (hsz'.trans (mul_le_mul_of_nonneg_left hsq he.le))

end HypoellipticAleksandrov.KineticAleksandrov.LocalA
