module

public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceFutureInterior
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BoundedSourceWeakIntegrability
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierBound
public import HypoellipticAleksandrov.KineticAleksandrov.LocalA.BallEvolution
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ExhaustionCauchyRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HypoellipticAleksandrov.KineticAleksandrov.Evolution.ComparisonRadial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.DuhamelTheorem
import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.UniquenessMeasure

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
open PDE
open Evolution Set

variable {d : ℕ}

section
open MeasureTheory Filter Metric
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- The literal positive bounded Borel potential is continuous on the open past cylinder. -/
theorem continuousOn_duhamelPotential_bounded_nonneg
    (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, 0 ≤ F p ∧ F p ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ T) := by
  classical
  intro p hp
  have hc : ContinuousAt (duhamelPotential K T F) p := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := min ((T - p.time) / 2) (ε / (16 * (M + 1)))
    have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hp.1)) (by positivity)
    have hδT : δ ≤ (T - p.time) / 2 := min_le_left _ _
    have hδε : δ * (16 * (M + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    let s := p.time + δ
    have hps : p.time < s := by dsimp [s]; linarith
    have hsT : s ≤ T := by dsimp [s]; linarith
    let f := {q : KineticPoint d | s < q.time}.indicator F
    let g := {q : KineticPoint d | q.time ≤ s}.indicator F
    have hfm : Measurable f := hF.indicator (measurableSet_lt measurable_const
      continuous_time.measurable)
    have hgm : Measurable g := hF.indicator (measurableSet_le continuous_time.measurable
      measurable_const)
    have hfb : ∀ q, 0 ≤ f q ∧ f q ≤ M := by
      intro q
      by_cases hq : s < q.time
      · simpa only [f, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        exact ⟨le_rfl, hM⟩
    have hgb : ∀ q, 0 ≤ g q ∧ g q ≤ M := by
      intro q
      by_cases hq : q.time ≤ s
      · simpa only [g, indicator_apply, mem_ofPred_eq, ite_eq_left hq] using hFb q
      · simp only [g, indicator_apply, mem_ofPred_eq, ite_eq_right hq]
        exact ⟨le_rfl, hM⟩
    have hfz : ∀ q, KineticPoint.equivProd d q ∉ boundedSourceFutureSet Ω γ s T →
        f q = 0 := by
      intro q hq
      by_cases hqt : s < q.time
      · have hqpast : KineticPoint.equivProd d q ∉ boundedSourcePast Ω γ T :=
          fun h => hq ⟨hqt, h⟩
        simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_left hqt, hFz q hqpast]
      · simp only [f, indicator_apply, mem_ofPred_eq, ite_eq_right hqt]
    have hgzero : ∀ q : KineticPoint d, s < q.time → g q = 0 := by
      intro q hq
      simp only [g, indicator_apply, mem_ofPred_eq, ite_eq_right (not_le_of_gt hq)]
    have hsplit : F = (fun q => f q + g q) := by
      funext q
      by_cases hq : s < q.time
      · simp only [f, g, indicator_apply, mem_ofPred_eq, ite_eq_left hq,
          ite_eq_right (not_le_of_gt hq), add_zero]
      · simp only [f, g, indicator_apply, mem_ofPred_eq, ite_eq_right hq,
          ite_eq_left (le_of_not_gt hq), zero_add]
    have hfa : ∀ q, |f q| ≤ M := fun q => by
      rw [abs_of_nonneg (hfb q).1]; exact (hfb q).2
    have hga : ∀ q, |g q| ≤ M := fun q => by
      rw [abs_of_nonneg (hgb q).1]; exact (hgb q).2
    have heq (q : KineticPoint d) : duhamelPotential K T F q =
        duhamelPotential K T f q + duhamelPotential K T g q := by
      conv_lhs => rw [hsplit]
      exact duhamelPotential_add_bounded K hΩ hγ f g hfm hgm M M hM hM hfa hga T q
    have hfuture := continuousOn_duhamelFuture_before_source hH hΩa hΩ hγ B b S K hreal
      hB hBs hb lam Lam m hlam hm hell hcoerc s T hsT f hfm M hM hfb hfz
    have hfutureAt := hfuture.continuousAt
      ((isOpen_evolutionPastOpenCylinder (isOpen_of_isAdmissibleEvolutionDomain hΩa)
        hγ s).mem_nhds ⟨hps, hp.2⟩)
    have hnear := hfutureAt.eventually (Metric.ball_mem_nhds _ (half_pos hε))
    have htime := continuous_time.continuousAt.eventually (Metric.ball_mem_nhds p.time hδ)
    filter_upwards [hnear, htime] with q hq hqt
    change dist (duhamelPotential K T f q) (duhamelPotential K T f p) < ε / 2 at hq
    change dist q.time p.time < δ at hqt
    rw [Real.dist_eq] at hq hqt
    have hqtime : q.time ≤ s := by
      have ht := (abs_lt.mp hqt).2
      dsimp only [s]
      linarith
    have hrecent (w : KineticPoint d) (hws : w.time ≤ s) :
        |duhamelPotential K T g w| ≤ (s - w.time) * M := by
      rw [duhamelPotential_eq_short_terminal K g s T hsT hgzero w]
      exact abs_duhamelPotential_le K g M hM hga w s hws
    have hbq : |duhamelPotential K T g q| ≤ 2 * δ * M := by
      have ht := (abs_lt.mp hqt).1
      exact (hrecent q hqtime).trans (mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hM)
    have hbp : |duhamelPotential K T g p| ≤ δ * M := by
      simpa only [s, add_sub_cancel_left] using hrecent p hps.le
    have habs : |duhamelPotential K T F q - duhamelPotential K T F p| ≤
        |duhamelPotential K T f q - duhamelPotential K T f p| +
          |duhamelPotential K T g q| + |duhamelPotential K T g p| := by
      rw [heq q, heq p]
      have hid (a b c d : ℝ) : (a + b) - (c + d) = (a - c) + (b - d) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (by
        have hh := abs_sub (duhamelPotential K T g q) (duhamelPotential K T g p)
        linarith)
    rw [Real.dist_eq]
    nlinarith
  exact hc.continuousWithinAt
end

section
open MeasureTheory
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Every signed bounded Borel source supported in the past domain has a continuous
literal potential there, with only the Hörmander input. -/
theorem continuousOn_duhamelPotential_bounded_signed
    (hH : HormanderHypoellipticityStatement)
    (hΩa : IsAdmissibleEvolutionDomain Ω) (hΩ : MeasurableSet Ω) (hγ : Continuous γ)
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (S : TerminalOperatorFamily Ω γ) (K : MovingFiberKernel Ω γ)
    (hreal : RealizesTerminalEvolution Ω γ hΩ B b S K)
    (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B)
    (hb : IsSmoothDrift b) (lam Lam m : ℝ) (hlam : 0 < lam) (hm : 0 < m)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (hcoerc : HasUnitDirectionDriftCoercivity m b)
    (T : ℝ) (F : KineticPoint d → ℝ) (hF : Measurable F) (M : ℝ) (hM : 0 ≤ M)
    (hFb : ∀ p, |F p| ≤ M)
    (hFz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → F p = 0) :
    ContinuousOn (duhamelPotential K T F) (evolutionPastOpenCylinder Ω γ T) := by
  let f := fun p => max (F p) 0
  let g := fun p => max (-F p) 0
  have hfm : Measurable f := hF.max measurable_const
  have hgm : Measurable g := hF.neg.max measurable_const
  have hfb (p : KineticPoint d) : 0 ≤ f p ∧ f p ≤ M :=
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hFb p)) hM⟩
  have hgb (p : KineticPoint d) : 0 ≤ g p ∧ g p ≤ M :=
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hFb p)) hM⟩
  have hfz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → f p = 0 := by
    intro p hp
    simp only [f, hFz p hp, max_self]
  have hgz : ∀ p, KineticPoint.equivProd d p ∉ boundedSourcePast Ω γ T → g p = 0 := by
    intro p hp
    simp only [g, hFz p hp, neg_zero, max_self]
  have hfc := continuousOn_duhamelPotential_bounded_nonneg hH hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T f hfm M hM hfb hfz
  have hgc := continuousOn_duhamelPotential_bounded_nonneg hH hΩa hΩ hγ B b S K hreal
    hB hBs hb lam Lam m hlam hm hell hcoerc T g hgm M hM hgb hgz
  have hsplit : F = (fun p => f p + -g p) := by
    funext p
    change F p = max (F p) 0 + -max (-F p) 0
    by_cases hp : 0 ≤ F p
    · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp), neg_zero, add_zero]
    · rw [max_eq_right (le_of_not_ge hp), max_eq_left (by linarith), neg_neg, zero_add]
  have heq : duhamelPotential K T F =
      (fun p => duhamelPotential K T f p - duhamelPotential K T g p) := by
    funext p
    conv_lhs => rw [hsplit]
    rw [duhamelPotential_add_bounded K hΩ hγ f (fun p => -g p) hfm hgm.neg M M hM hM
      (fun p => by rw [abs_of_nonneg (hfb p).1]; exact (hfb p).2)
      (fun p => by rw [abs_neg, abs_of_nonneg (hgb p).1]; exact (hgb p).2),
      duhamelPotential_neg]
    rfl
  rw [heq]
  exact hfc.sub hgc
end

section
open MeasureTheory Filter
open scoped Topology
variable {d : ℕ} {Ω : Set (Vec d)} {γ : ℝ → Vec d}

/-- Signed bounded potentials tend to zero at every point of the terminal face. -/
theorem tendsto_duhamelPotential_terminal (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (T : ℝ) (p : KineticPoint d) (hp : p.time = T) :
    Tendsto (duhamelPotential K T g) (𝓝 p) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have hbound : Continuous (fun q : KineticPoint d => |T - q.time| * M) :=
    (continuous_const.sub continuous_time).abs.mul continuous_const
  have hzero : Tendsto (fun q : KineticPoint d => |T - q.time| * M) (𝓝 p) (𝓝 0) := by
    simpa only [hp, sub_self, abs_zero, zero_mul] using (hbound.continuousAt (x := p)).tendsto
  apply squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hzero
  rw [Real.norm_eq_abs]
  exact abs_duhamelPotential_le_abs_time K g M hM hgb q T

/-- The zero extension is continuous at terminal points for every bounded signed source. -/
theorem continuousAt_duhamelPotential_terminal (K : MovingFiberKernel Ω γ)
    (g : KineticPoint d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ p, |g p| ≤ M) (T : ℝ) (p : KineticPoint d) (hp : p.time = T) :
    ContinuousAt (duhamelPotential K T g) p := by
  rw [ContinuousAt, duhamelPotential_eq_zero_of_terminal_le K T g p hp.ge]
  exact tendsto_duhamelPotential_terminal K g M hM hgb T p hp
end

section
open HypoellipticAleksandrov Parabolic Matrix
open scoped MatrixOrder
section
variable (c : Vec d) (R lam : ℝ)
include c R lam

/-- Quadratic source barrier in the diffused coordinate. -/
def boundedSourceQuadratic
    (p : KineticPoint d) : ℝ :=
  (R ^ 2 - vecNormSq (p.position - c)) / (2 * (d : ℝ) * lam)

/-- The quadratic barrier is continuous without any sign assumptions on its parameters. -/
theorem continuous_boundedSourceQuadratic :
    Continuous (boundedSourceQuadratic c R lam) :=
  (continuous_const.sub
    ((contDiff_vecNormSq_sub c).continuous.comp continuous_position)).div_const _

/-- Every coordinate slice of the quadratic barrier has the required classical regularity. -/
theorem isSliceRegularAt_boundedSourceQuadratic (p : KineticPoint d) :
    IsSliceRegularAt (boundedSourceQuadratic c R lam) p := by
  unfold boundedSourceQuadratic
  refine ⟨?_, ?_, ?_⟩
  · change DifferentiableAt ℝ (fun _ : ℝ =>
      (R ^ 2 - vecNormSq (p.position - c)) / (2 * (d : ℝ) * lam)) p.time
    exact differentiableAt_const _
  · change ContDiffAt ℝ 2 (fun y : Vec d =>
      (R ^ 2 - vecNormSq (y - c)) / (2 * (d : ℝ) * lam)) p.position
    exact ((contDiff_const.sub (contDiff_vecNormSq_sub c)).div_const _).contDiffAt
  · change ContDiffAt ℝ 2 (fun _ : Vec d =>
      (R ^ 2 - vecNormSq (p.position - c)) / (2 * (d : ℝ) * lam)) p.velocity
    exact contDiffAt_const

end

/-- Lower Loewner ellipticity controls the trace in the exact dimension normalization. -/
theorem trace_ge_of_smul_one_le {A : Mat d} {lam : ℝ}
    (h : lam • (1 : Mat d) ≤ A) : (d : ℝ) * lam ≤ A.trace := by
  have htrace := (Matrix.le_iff.mp h).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one] at htrace
  simp at htrace
  linarith

/-- The unregularized kinetic operator of the quadratic barrier. -/
theorem viscousTransportedOperator_boundedSourceQuadratic
    (B : FullKineticCoefficient d) (b : Vec d → Vec d)
    (c : Vec d) (R lam : ℝ) (p : KineticPoint d) :
    viscousTransportedOperator B b 0 (boundedSourceQuadratic c R lam) p =
      -(2 * (B p.time p.position p.velocity).trace) / (2 * (d : ℝ) * lam) := by
  let Ψ : ℝ → ℝ := fun s => (R ^ 2 - s) / (2 * (d : ℝ) * lam)
  have hΨ : ContDiff ℝ 2 Ψ := (contDiff_const.sub contDiff_id).div_const _
  have hd : ∀ s, deriv Ψ s = -(1 / (2 * (d : ℝ) * lam)) := by
    intro s
    simpa only [Pi.sub_apply, id_eq, zero_sub, neg_div] using
      (((hasDerivAt_const s (R ^ 2)).sub (hasDerivAt_id s)).div_const
        (2 * (d : ℝ) * lam)).deriv
  have hdd : ∀ s, deriv (deriv Ψ) s = 0 := by
    intro s
    rw [funext hd]
    exact deriv_const _ _
  have hdiff : matrixContraction (B p.time p.position p.velocity)
      (diffusedHessian (boundedSourceQuadratic c R lam) p) =
      -(2 * (B p.time p.position p.velocity).trace) / (2 * (d : ℝ) * lam) := by
    rw [diffusedHessian_eq_sliceHessian]
    change matrixContraction _ (sliceHessian (fun y => Ψ (vecNormSq (y - c))) _) = _
    rw [matrixContraction_sliceHessian_comp_vecNormSq_sub hΨ.contDiffAt, hd, hdd]
    ring
  have ht : kineticTimeDerivative (boundedSourceQuadratic c R lam) p = 0 := by
    change deriv (fun _ : ℝ =>
      (R ^ 2 - vecNormSq (p.position - c)) / (2 * (d : ℝ) * lam)) p.time = 0
    exact deriv_const _ _
  have hv : kineticVelocityGradient (boundedSourceQuadratic c R lam) p = 0 := by
    ext i
    change fderiv ℝ (fun _ : Vec d =>
      (R ^ 2 - vecNormSq (p.position - c)) / (2 * (d : ℝ) * lam))
        p.velocity (basisVec i) = 0
    rw [fderiv_const_apply]
    rfl
  rw [viscousTransportedOperator_apply, transportedForwardOperator_apply,
    fullKineticCoefficientAt_apply, ht, hdiff, hv]
  simp only [vecDot, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, zero_mul]

/-- Positive dimension and lower ellipticity make the quadratic a source-one supersolution. -/
theorem viscousTransportedOperator_boundedSourceQuadratic_le
    (hd : 0 < d) {lam Lam : ℝ} (hlam : 0 < lam)
    (B : FullKineticCoefficient d) (hell : HasEverywhereLoewnerBounds lam Lam B)
    (b : Vec d → Vec d) (c : Vec d) (R : ℝ) (p : KineticPoint d) :
    viscousTransportedOperator B b 0 (boundedSourceQuadratic c R lam) p ≤ -1 := by
  rw [viscousTransportedOperator_boundedSourceQuadratic]
  have htr := trace_ge_of_smul_one_le (hell p.time p.position p.velocity).1
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hdR) hlam)).2
  nlinarith only [htr]

/-- Smoothness in transported coordinates implies slice regularity of the literal potential. -/
theorem boundedSource_sliceRegular_of_smooth (u : KineticPoint d → ℝ)
    (p : KineticPoint d)
    (hu : ContDiffAt ℝ (⊤ : ℕ∞) (u ∘ evolutionHomeomorph d)
      ((evolutionHomeomorph d).symm p)) : IsSliceRegularAt u p := by
  apply IsSliceRegularAt.of_contDiffAt
  have h := hu.comp (p.time, p.position, p.velocity)
    (evolutionProdCLE d).symm.contDiff.contDiffAt
  have hraw : rawLift u = (u ∘ evolutionHomeomorph d) ∘ (evolutionProdCLE d).symm := by
    funext q
    change u ⟨q.1, q.2.1, q.2.2⟩ = u (evolutionHomeomorph d (Occupation.packQ d q))
    rw [duhamel_homeomorph_packQ]
  rw [hraw]
  exact h.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))

/-- The quadratic barrier is nonnegative on the closed ball in the actual Euclidean geometry. -/
theorem boundedSourceQuadratic_nonneg {lam : ℝ}
    (hlam : 0 < lam) (c : Vec d) (R : ℝ) (p : KineticPoint d)
    (hp : p.position ∈ closure (euclideanBall c R)) :
    0 ≤ boundedSourceQuadratic c R lam p := by
  have hs : closure (euclideanBall c R) ⊆
      {y : Vec d | vecNormSq (y - c) ≤ R ^ 2} := by
    apply closure_minimal
    · intro y hy
      change vecNormSq (y - c) < R ^ 2 at hy
      exact le_of_lt hy
    · exact isClosed_le (contDiff_vecNormSq_sub c).continuous continuous_const
  exact div_nonneg (sub_nonneg.mpr (hs hp))
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg d)) hlam.le)
end

section
open HypoellipticAleksandrov Parabolic
open scoped Topology
/-- The stationary moving-domain convention recovers exactly the given ball. -/
theorem boundedSource_stationary_domain (c : Vec d) (R t : ℝ) :
    movingDomain (euclideanBall c R) (fun _ => 0) t = euclideanBall c R := by simp

/-- Smooth compact sources bounded by one satisfy the uniform quadratic comparison. -/
theorem duhamel_smooth_le_boundedSourceQuadratic
    (hH : HormanderHypoellipticityStatement) {d : ℕ} (hd : 0 < d)
    {c : Vec d} {R : ℝ} (hR : 0 < R) {lam Lam m Lb : ℝ}
    (hlam : 0 < lam) (hm : 0 < m)
    (B : FullKineticCoefficient d) (hB : IsSmoothFullKineticCoefficient B)
    (hBs : IsSymmetricFullKineticCoefficient B)
    (hell : HasEverywhereLoewnerBounds lam Lam B)
    (b : Vec d → Vec d) (hb : IsSmoothDrift b)
    (hbounds : HasTransportBounds m Lb b)
    (S : TerminalOperatorFamily (euclideanBall c R) (fun _ => 0))
    (K : MovingFiberKernel (euclideanBall c R) (fun _ => 0))
    (hreal : RealizesTerminalEvolution (euclideanBall c R) (fun _ => 0)
      (isOpen_euclideanBall c R).measurableSet B b S K)
    (g : KineticPoint d → ℝ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hgs : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × EvolutionAmbientState d =>
      g ⟨q.1, q.2.1, q.2.2⟩)) (hgn : ∀ p, 0 ≤ g p) (hgb : ∀ p, g p ≤ 1)
    (T : ℝ) (hs : tsupport g ⊆
      evolutionPastOpenCylinder (euclideanBall c R) (fun _ => 0) T)
    (p : KineticPoint d)
    (hp : p ∈ evolutionPastClosedCylinder (euclideanBall c R) (fun _ => 0) T) :
    duhamelPotential K T g p ≤ boundedSourceQuadratic c R lam p := by
  have hΩ := LocalA.localBall_admissible c hR
  have hΩm := (isOpen_euclideanBall c R).measurableSet
  have hγ : Continuous (fun _ : ℝ => (0 : Vec d)) := continuous_const
  let W := duhamelPotential K T g
  let Q := boundedSourceQuadratic c R lam
  have hWc := continuousOn_duhamelPotential hΩ hΩm hγ B b S K hreal
    g hgn hg hc hgs T hs
  have hWs := duhamelPotential_contDiffOn hH hΩ hΩm hγ B b S K hreal
    hB hBs hb g hgn hg hc hgs T hs hlam hm hell hbounds.2
  have hWe := duhamelPotential_source_equation hH hΩ hΩm hγ B b S K hreal
    hB hBs hb g hgn hg hc hgs T hs hlam hm hell hbounds.2
  have hU := (isOpen_duhamelCylinder (isOpen_euclideanBall c R) hγ T).preimage
    (evolutionHomeomorph d).continuous
  have hreg : ∀ q ∈ evolutionPastOpenCylinder (euclideanBall c R) (fun _ => 0) T,
      IsSliceRegularAt W q := by
    intro q hq
    apply boundedSource_sliceRegular_of_smooth
    have hqm : (evolutionHomeomorph d).symm q ∈
        evolutionHomeomorph d ⁻¹'
          evolutionPastOpenCylinder (euclideanBall c R) (fun _ => 0) T := by
      simpa using hq
    exact hWs.contDiffAt (hU.mem_nhds hqm)
  have hslab : movingClosedSlab (euclideanBall c R) (fun _ => 0) p.time T ⊆
      evolutionPastClosedCylinder (euclideanBall c R) (fun _ => 0) T :=
    fun q hq => ⟨hq.2.1, hq.2.2⟩
  have hactive : movingActiveSlab (euclideanBall c R) (fun _ => 0) p.time T ⊆
      evolutionPastOpenCylinder (euclideanBall c R) (fun _ => 0) T :=
    fun q hq => ⟨hq.2.1, hq.2.2⟩
  have hQn : ∀ q ∈ movingClosedSlab (euclideanBall c R) (fun _ => 0) p.time T,
      0 ≤ Q q := by
    intro q hq
    apply boundedSourceQuadratic_nonneg hlam c R
    simpa only [boundedSource_stationary_domain] using hq.2.2
  have hmax := growth_comparison (isOpen_euclideanBall c R) hγ hlam hell hbounds.1
    (le_refl 0) zero_le_one (a := p.time) (T := T) (u := fun q => W q - Q q)
    ?_ ?_ ?_ ?_ ?_ ?_ p ⟨le_rfl, hp.1, hp.2⟩
  · exact sub_nonpos.mp hmax
  · refine ⟨T - p.time, fun q hq => ?_⟩
    have hw := (duhamelPotential_nonneg_le K T g hgn 1 zero_le_one hgb q hq.2.1).2
    dsimp only [W, Q]
    have hqn := hQn q hq
    dsimp only [Q] at hqn
    linarith only [hw, hqn, hq.1]
  · exact (hWc.mono hslab).sub (continuous_boundedSourceQuadratic c R lam).continuousOn
  · intro q hq
    exact (hreg q (hactive hq)).sub (isSliceRegularAt_boundedSourceQuadratic c R lam q)
  · intro q hq
    rw [viscousTransportedOperator_sub (hreg q (hactive hq))
      (isSliceRegularAt_boundedSourceQuadratic c R lam q)]
    have hw : viscousTransportedOperator B b 0 W q = -g q := by
      rw [viscousTransportedOperator_zero]
      exact hWe q (hactive hq)
    have hqv := viscousTransportedOperator_boundedSourceQuadratic_le hd hlam B hell b c R q
    change 0 ≤ viscousTransportedOperator B b 0 W q -
      viscousTransportedOperator B b 0 Q q
    rw [hw]
    exact sub_nonneg.mpr (hqv.trans (neg_le_neg (hgb q)))
  · intro q hq ht
    have hw := duhamelPotential_eq_zero_of_terminal_le K T g q ht.ge
    change W q - Q q ≤ 0
    dsimp only [W]
    rw [hw, zero_sub]
    exact neg_nonpos.mpr (hQn q hq)
  · intro q hq hfront
    have hnot :=
      ((isOpen_movingDomain_of_isAdmissibleEvolutionDomain (fun _ => 0) hΩ q.time
        ).frontier_eq ▸ hfront).2
    have hw := duhamelPotential_eq_zero_of_not_mem K T g q hnot
    change W q - Q q ≤ 0
    dsimp only [W]
    rw [hw, zero_sub]
    exact neg_nonpos.mpr (hQn q hq)
end

section
open MeasureTheory
open scoped ENNReal
/-- Uniform bounds on smooth compact tests control the mass of a finite measure supported in U. -/
theorem boundedSource_measure_mass_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) (hμ : μ Uᶜ = 0) (C : ℝ) (hC : 0 ≤ C)
    (ht : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ U → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → ∫ x, φ x ∂μ ≤ C) :
    μ.real univ ≤ C := by
  have hbound : μ U ≤ ENNReal.ofReal C := by
    refine le_of_forall_lt fun r hr => ?_
    obtain ⟨K, hKU, hK, hrK⟩ := hU.exists_lt_isCompact hr
    obtain ⟨φ, hφ, hφc, hφU, hφb, hφone⟩ := exists_smooth_cutoff hK hU hKU
    have htest := ht φ hφ hφc hφU hφb
    have hKi : Integrable (K.indicator (1 : E → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hK.measurableSet
    have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hKreal : μ.real K ≤ C := by
      rw [← integral_indicator_one hK.measurableSet]
      refine (integral_mono hKi hφi (fun x => ?_)).trans htest
      by_cases hx : x ∈ K
      · simp only [indicator_of_mem hx, Pi.one_apply, hφone x hx, le_refl]
      · simpa only [indicator_of_notMem hx] using (hφb x).1
    have hKbound : μ K ≤ ENNReal.ofReal C := by
      apply (ENNReal.toReal_le_toReal (measure_ne_top μ K) ENNReal.ofReal_ne_top).mp
      simpa only [Measure.real, ENNReal.toReal_ofReal hC] using hKreal
    exact hrK.trans_le hKbound
  have heq : μ U = μ univ := by
    have h := measure_add_measure_compl hU.measurableSet (μ := μ)
    simpa only [hμ, add_zero] using h
  rw [heq] at hbound
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal hC)

section
variable (hH : HormanderHypoellipticityStatement) {d : ℕ} (hd : 0 < d) {c : Vec d} {R : ℝ} (hR : 0 < R) {lam Lam m Lb : ℝ} (hlam : 0 < lam) (hm : 0 < m) (B : FullKineticCoefficient d) (hB : IsSmoothFullKineticCoefficient B) (hBs : IsSymmetricFullKineticCoefficient B) (hell : HasEverywhereLoewnerBounds lam Lam B) (b : Vec d → Vec d) (hb : IsSmoothDrift b) (hbounds : HasTransportBounds m Lb b) (S : TerminalOperatorFamily (euclideanBall c R) (fun _ => 0)) (K : MovingFiberKernel (euclideanBall c R) (fun _ => 0)) (hreal : RealizesTerminalEvolution (euclideanBall c R) (fun _ => 0) (isOpen_euclideanBall c R).measurableSet B b S K)
include hH hd hR hlam hm hB hBs hell hb hbounds hreal

/-- The source-action measure from one starting point has quadratically controlled mass. -/
theorem boundedSourceActionMeasure_dirac_mass_le_quadratic
    (T : ℝ) (p : KineticPoint d)
    (hp : p ∈ evolutionPastClosedCylinder (euclideanBall c R) (fun _ => 0) T) :
    (boundedSourceActionMeasure K (Measure.dirac p) p.time T).real univ ≤
      boundedSourceQuadratic c R lam p := by
  let μ := boundedSourceActionMeasure K (Measure.dirac p) p.time T
  have hΩm := (isOpen_euclideanBall c R).measurableSet
  have hγ : Continuous (fun _ : ℝ => (0 : Vec d)) := continuous_const
  have hU := isOpen_boundedSourcePast (isOpen_euclideanBall c R) hγ T
  have hμ := boundedSourceActionMeasure_compl_past K hΩm hγ (Measure.dirac p) p.time T
  have hQn : 0 ≤ boundedSourceQuadratic c R lam p := by
    apply boundedSourceQuadratic_nonneg hlam c R
    simpa only [boundedSource_stationary_domain] using hp.2
  apply boundedSource_measure_mass_le μ hU hμ _ hQn
  intro φ hφ hφc hφU hφb
  let g := φ ∘ KineticPoint.equivProd d
  have hg := hφ.continuous.comp (KineticPoint.homeomorphProd d).continuous
  have hgc := hφc.comp_homeomorph (KineticPoint.homeomorphProd d)
  have hgs := hφ
  have hgn : ∀ q, 0 ≤ g q := fun q => (hφb _).1
  have hgb : ∀ q, g q ≤ 1 := fun q => (hφb _).2
  have hga : ∀ q, |g q| ≤ 1 := fun q => by rw [abs_of_nonneg (hgn q)]; exact hgb q
  have hgU : tsupport g ⊆
      evolutionPastOpenCylinder (euclideanBall c R) (fun _ => 0) T := by
    rw [boundedSourceTest_support]
    intro q hq
    exact hφU hq
  have hi := integral_boundedSourceActionMeasure K hΩm hγ (Measure.dirac p) p.time T
    g hg.measurable 1 zero_le_one hga
  change (∫ q, φ q ∂μ) =
    ∫ q, (∫ r in Ioo p.time T, duhamelIntegrand K g q r) ∂Measure.dirac p at hi
  rw [integral_dirac, ← duhamelPotential_eq_integral_window K g p le_rfl] at hi
  rw [hi]
  exact duhamel_smooth_le_boundedSourceQuadratic hH hd hR hlam hm B hB hBs hell
    b hb hbounds S K hreal g hg hgc hgs hgn hgb T hgU p hp

/-- Signed bounded Borel potentials inherit the uniform quadratic barrier. -/
theorem abs_duhamelPotential_le_boundedSourceQuadratic
    (g : KineticPoint d → ℝ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ q, |g q| ≤ M) (T : ℝ) (p : KineticPoint d)
    (hp : p ∈ evolutionPastClosedCylinder (euclideanBall c R) (fun _ => 0) T) :
    |duhamelPotential K T g p| ≤ boundedSourceQuadratic c R lam p * M := by
  let μ := boundedSourceActionMeasure K (Measure.dirac p) p.time T
  have hΩm := (isOpen_euclideanBall c R).measurableSet
  have hγ : Continuous (fun _ : ℝ => (0 : Vec d)) := continuous_const
  have hi := integral_boundedSourceActionMeasure K hΩm hγ (Measure.dirac p) p.time T
    g hg M hM hgb
  rw [integral_dirac, ← duhamelPotential_eq_integral_window K g p le_rfl] at hi
  have hnorm := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun q => g ⟨q.1, q.2.1, q.2.2⟩) (C := M)
    (Filter.Eventually.of_forall fun q => by rw [Real.norm_eq_abs]; exact hgb _)
  rw [Real.norm_eq_abs, hi] at hnorm
  have hmass := boundedSourceActionMeasure_dirac_mass_le_quadratic hH hd hR hlam hm
    B hB hBs hell b hb hbounds S K hreal T p hp
  exact hnorm.trans ((mul_le_mul_of_nonneg_left hmass hM).trans_eq (mul_comm _ _))

/-- The two independent barriers give the source-needed minimum with exact normalization. -/
theorem abs_duhamelPotential_le_time_min_quadratic
    (g : KineticPoint d → ℝ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hgb : ∀ q, |g q| ≤ M) (T : ℝ) (p : KineticPoint d)
    (hp : p ∈ evolutionPastClosedCylinder (euclideanBall c R) (fun _ => 0) T) :
    |duhamelPotential K T g p| ≤
      min (T - p.time) (boundedSourceQuadratic c R lam p) * M := by
  rw [min_mul_of_nonneg _ _ hM]
  exact le_min (abs_duhamelPotential_le K g M hM hgb p T hp.1)
    (abs_duhamelPotential_le_boundedSourceQuadratic hH hd hR hlam hm B hB hBs hell
      b hb hbounds S K hreal g hg M hM hgb T p hp)
end

end

end HypoellipticAleksandrov.KineticAleksandrov.SectionTwo
