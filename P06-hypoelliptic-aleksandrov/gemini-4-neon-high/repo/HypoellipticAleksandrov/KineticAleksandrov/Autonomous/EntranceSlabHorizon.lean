module

public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.EnlargedVisitMassCanonical
public import HypoellipticAleksandrov.KineticAleksandrov.Autonomous.NestedStripRestart

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov.Autonomous
open Finset

variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval)

section
open Set MeasureTheory HypoellipticAleksandrov
section
variable (c : Clock) (mu : Measure Point)

/-- Entrance-supported finite measures have an integrable source quadratic. -/
theorem entranceSlabQuadratic_integrable
    [IsFiniteMeasure mu] (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) :
    Integrable (fun p => visitQuadratic c (p.velocity 0)) mu := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
  filter_upwards [hmu] with p hp
  change ‖visitQuadratic c (p.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [Real.norm_eq_abs, abs_of_nonneg
    ((by positivity : 0 ≤ 5 * c.r ^ 2 / 16).trans
      (visitQuadratic_entrance_lower c hp))]
  exact visitQuadratic_le c _

/-- The lower quadratic bound survives restriction to any measurable time slab. -/
theorem entranceSlabQuadratic_mass_lower
    [IsFiniteMeasure mu] (hmu : ∀ᵐ p ∂mu, p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
      ∫ p, visitQuadratic c (p.velocity 0) ∂mu := by
  have h := integral_mono_ae (integrable_const (5 * c.r ^ 2 / 16))
    (entranceSlabQuadratic_integrable c mu hmu)
    (hmu.mono fun _ hp => visitQuadratic_entrance_lower c hp)
  simpa only [integral_const, smul_eq_mul, Measure.real, mul_comm] using h

end

section
variable (b : ℝ)

/-- A visit starting at the right endpoint contributes its actual initial quadratic value. -/
theorem entranceSlabQuadratic_terminal_at_start (p : Point)
    (ht : p.time = b) (hv : p.velocity 0 ∈ (visitActiveUnion c J).carrier) :
    (∫ q, visitQuadratic c (q.velocity 0)
      ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) =
        visitQuadratic c (p.velocity 0) := by
  unfold enlargedActiveTerminalFamily
  rw [ite_eq_left ⟨ht, hv⟩, integral_dirac]

/-- Before its right endpoint the slab identity is the actual active Green identity. -/
theorem entranceSlabQuadratic_point_identity
    (hJ : closure c.active ⊆ J.carrier) (p : Point)
    (ht : p.time < b) (hv : p.velocity 0 ∈ (visitActiveUnion c J).carrier) :
    visitQuadratic c (p.velocity 0) =
      (∫ q, visitQuadratic c (q.velocity 0)
        ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) +
      ∫ q, 2 * A.a (q.position 0) (q.velocity 0)
        ∂enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p := by
  classical
  have hp : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b := ⟨ht, hv⟩
  let ep := enlargedVisitPole (visitActiveUnion c J) b ⟨p, hp⟩
  have hi := visitQuadratic_active_identity hH hLE hlam hLam A c J b ep
  have he : enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) b ep := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
      finiteUnionExit hH hLE hlam hLam A (visitActiveUnion c J) b
        (enlargedVisitPole _ b ⟨p, h⟩) else 0) = _
    rw [dite_eq_left hp]
  have hg : enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
      finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) b ep := by
    change (if h : p ∈ enlargedVisitPoleSet (visitActiveUnion c J) b then
      finiteUnionGreen hH hLE hlam hLam A (visitActiveUnion c J) b
        (enlargedVisitPole _ b ⟨p, h⟩) else 0) = _
    rw [dite_eq_left hp]
  let E := enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b
  have hz := enlargedActiveExit_ae_quadratic_zero_or_terminal
    hH hLE hlam hLam A c J b hJ (Measure.dirac p)
  rw [Measure.dirac_bind E.measurable p] at hz
  have heq : (∫ q, visitQuadratic c (q.velocity 0) ∂E p) =
      ∫ q, visitQuadratic c (q.velocity 0)
        ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p := by
    unfold enlargedActiveTerminalFamily
    rw [ite_eq_right (fun h => (ne_of_lt ht) h.1)]
    rw [← integral_indicator
      (isClosed_eq continuous_time continuous_const).measurableSet]
    apply integral_congr_ae
    filter_upwards [hz] with q hq
    rcases hq with hq | hq
    · simp only [indicator, mem_ofPred_eq, hq, ite_true]
    · by_cases hqb : q.time = b
      · simp only [indicator, mem_ofPred_eq, hqb, ite_true]
      · simp only [indicator, mem_ofPred_eq, hqb, ite_false, hq]
  rw [← he, ← hg] at hi
  rw [heq] at hi
  have hn : (fun q : Point => -2 * A.a (q.position 0) (q.velocity 0)) =
      -(fun q => 2 * A.a (q.position 0) (q.velocity 0)) := by
    funext q
    simp only [Pi.neg_apply, neg_mul]
  rw [hn, integral_neg', sub_neg_eq_add] at hi
  exact hi

/-- The point identity includes visits starting exactly at the slab's right endpoint. -/
theorem entranceSlabQuadratic_closed_point_identity
    (hJ : closure c.active ⊆ J.carrier) (p : Point)
    (ht : p.time ≤ b) (hv : p.velocity 0 ∈ (visitActiveUnion c J).carrier) :
    visitQuadratic c (p.velocity 0) =
      (∫ q, visitQuadratic c (q.velocity 0)
        ∂enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p) +
      ∫ q, 2 * A.a (q.position 0) (q.velocity 0)
        ∂enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p := by
  classical
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact entranceSlabQuadratic_point_identity hH hLE hlam hLam A c J b hJ p hlt hv
  · have hg : enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b p =
        0 := by
      exact dite_eq_right (fun h => (ne_of_lt h.1) heq)
    rw [hg, integral_zero_measure, add_zero,
      entranceSlabQuadratic_terminal_at_start hH hLE hlam hLam A c J b p heq hv]
end

end

section
open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
open scoped Classical
/-- The guard for the zero-duration branch of the actual terminal family is measurable. -/
theorem entranceSlabTerminal_guard_measurable (c : Clock) (J : Interval) (b : ℝ) :
    MeasurableSet {p : Point | p.time = b ∧
      p.velocity 0 ∈ (visitActiveUnion c J).carrier} :=
  (isClosed_eq continuous_time continuous_const).measurableSet.inter
    ((visitActiveUnion c J).isOpen_carrier.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)

/-- The existing terminal family, packaged as a measurable finite kernel. -/
def entranceSlabTerminalKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    Kernel Point Point :=
  Kernel.piecewise (entranceSlabTerminal_guard_measurable c J b) Kernel.id
    ((enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b).restrict
      (show MeasurableSet {p : Point | p.time = b} from
        (isClosed_eq continuous_time continuous_const).measurableSet))

/-- The finite kernel is exactly the canonical terminal family at every pole. -/
theorem entranceSlabTerminalKernel_apply (b : ℝ) (p : Point) :
    entranceSlabTerminalKernel hH hLE hlam hLam A c J b p =
      enlargedActiveTerminalFamily hH hLE hlam hLam A c J b p := rfl

/-- Each actual terminal family has a uniform finite mass bound. -/
instance entranceSlabTerminalKernel_isFiniteKernel
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ) :
    IsFiniteKernel (entranceSlabTerminalKernel hH hLE hlam hLam A c J b) := by
  unfold entranceSlabTerminalKernel
  infer_instance

/-- The actual terminal family is measurable, including its initial-value branch. -/
theorem entranceSlabTerminalFamily_measurable (b : ℝ) :
    Measurable (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b) :=
  (entranceSlabTerminalKernel hH hLE hlam hLam A c J b).measurable

/-- A mixture of actual terminal families is finite for any finite starting measure. -/
instance entranceSlabTerminal_bind_isFiniteMeasure
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (b : ℝ)
    (mu : Measure Point) [IsFiniteMeasure mu] :
    IsFiniteMeasure (mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)) :=
  inferInstanceAs (IsFiniteMeasure
    (entranceSlabTerminalKernel hH hLE hlam hLam A c J b ∘ₘ mu))

section
variable (b : ℝ) (mu : Measure Point)

/-- Actual terminal mixtures remain in the closed active velocity interval. -/
theorem entranceSlabTerminal_ae_velocity :
    ∀ᵐ q ∂mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b),
      q.velocity 0 ∈ closure c.active := by
  change ∀ᵐ q ∂(entranceSlabTerminalKernel hH hLE hlam hLam A c J b ∘ₘ mu), _
  apply Measure.ae_comp_of_ae_ae
    (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)
  apply Filter.Eventually.of_forall
  intro p
  rw [entranceSlabTerminalKernel_apply]
  unfold enlargedActiveTerminalFamily
  split
  · rename_i hp
    apply (ae_dirac_iff (isClosed_closure.measurableSet.preimage
      ((continuous_apply 0).comp continuous_velocity).measurable)).mpr
    exact subset_closure (((visitActiveUnion_carrier c J).le hp.2).1)
  · have hz := enlargedActiveExitMixture_ae_velocity hH hLE hlam hLam A c J b
      (Measure.dirac p)
    rw [Measure.dirac_bind
      (enlargedVisitExitKernel hH hLE hlam hLam A (visitActiveUnion c J) b).measurable p]
      at hz
    exact hz.filter_mono (ae_mono Measure.restrict_le_self)

/-- The source quadratic is integrable on every finite actual terminal mixture. -/
theorem entranceSlabTerminal_quadratic_integrable [IsFiniteMeasure mu] :
    Integrable (fun q => visitQuadratic c (q.velocity 0))
      (mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)) := by
  apply Integrable.mono' (integrable_const (9 * c.r ^ 2 / 16))
    (((visitQuadratic_smooth c).continuous.comp
      ((continuous_apply 0).comp continuous_velocity)).measurable.aestronglyMeasurable)
  filter_upwards [entranceSlabTerminal_ae_velocity hH hLE hlam hLam A c J b mu] with q hq
  change ‖visitQuadratic c (q.velocity 0)‖ ≤ 9 * c.r ^ 2 / 16
  rw [Real.norm_eq_abs, abs_of_nonneg (visitQuadratic_nonneg c hq)]
  exact visitQuadratic_le c _

end

/-- Outside the open active interval the source quadratic is nonpositive. -/
theorem entranceSlabQuadratic_nonpos (c : Clock) (v : ℝ) (hv : v ∉ c.active) :
    visitQuadratic c v ≤ 0 := by
  have hr := c.positive
  change ¬(c.vbar - 3 * c.r / 4 < v ∧ v < c.vbar + 3 * c.r / 4) at hv
  rw [visitQuadratic]
  by_cases hl : c.vbar - 3 * c.r / 4 < v
  · have hu : c.vbar + 3 * c.r / 4 ≤ v := le_of_not_gt (fun h => hv ⟨hl, h⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr hu)
  · have hl' : v ≤ c.vbar - 3 * c.r / 4 := le_of_not_gt hl
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl') (by linarith)

/-- The quadratic terminal contribution charges only the open active band. -/
theorem entranceSlabQuadratic_integral_le_active (c : Clock) (mu : Measure Point)
    [IsFiniteMeasure mu] (hi : Integrable (fun q => visitQuadratic c (q.velocity 0)) mu) :
    (∫ q, visitQuadratic c (q.velocity 0) ∂mu) ≤
      9 * c.r ^ 2 / 16 * (mu {q | q.velocity 0 ∈ c.active}).toReal := by
  let B : Set Point := {q | q.velocity 0 ∈ c.active}
  have hB : MeasurableSet B := isOpen_Ioo.measurableSet.preimage
    ((continuous_apply 0).comp continuous_velocity).measurable
  have hm := integral_mono_ae hi ((integrable_const (9 * c.r ^ 2 / 16)).indicator hB)
    (Filter.Eventually.of_forall fun q => by
      by_cases hq : q ∈ B
      · rw [indicator_of_mem hq]
        exact visitQuadratic_le c _
      · rw [indicator_of_notMem hq]
        exact entranceSlabQuadratic_nonpos c _ hq)
  rw [integral_indicator hB] at hm
  simpa only [integral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, mul_comm] using hm

/-- Removing starts can only decrease the actual terminal mixture. -/
theorem entranceSlabTerminal_restrict_bind_le (b : ℝ)
    (mu : Measure Point) (D : Set Point) :
    (mu.restrict D).bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b) ≤
      mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b) := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.bind_apply hB
    (entranceSlabTerminalFamily_measurable hH hLE hlam hLam A c J b).aemeasurable,
    Measure.bind_apply hB
      (entranceSlabTerminalFamily_measurable hH hLE hlam hLam A c J b).aemeasurable]
  exact lintegral_mono' Measure.restrict_le_self le_rfl
end

section
open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
section
variable (a b : ℝ)

/-- A lower time bound makes the clipped active occupation of any finite start measure finite. -/
theorem entranceSlabGreen_isFiniteMeasure
    (mu : Measure Point) [IsFiniteMeasure mu] (ha : ∀ᵐ p ∂mu, a ≤ p.time) :
    IsFiniteMeasure
      (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ mu) := by
  rw [enlargedVisitGreen_comp_eq_clipped hH hLE hlam hLam A (visitActiveUnion c J) a b mu ha]
  infer_instance

/-- Finite mixtures of starts up to `b` obey the exact actual terminal/occupation identity. -/
theorem entranceSlabQuadratic_integrated_identity
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, a ≤ p.time ∧ p.time ≤ b ∧
      p.velocity 0 ∈ (visitActiveUnion c J).carrier) :
    (∫ p, visitQuadratic c (p.velocity 0) ∂mu) =
      (∫ q, visitQuadratic c (q.velocity 0)
        ∂mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)) +
      ∫ q, 2 * A.a (q.position 0) (q.velocity 0)
        ∂(enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ mu) := by
  let K := entranceSlabTerminalKernel hH hLE hlam hLam A c J b
  let G := enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b
  let f := fun p : Point => visitQuadratic c (p.velocity 0)
  let g := fun p : Point => 2 * A.a (p.position 0) (p.velocity 0)
  have : IsFiniteMeasure (G ∘ₘ mu) := entranceSlabGreen_isFiniteMeasure
    hH hLE hlam hLam A c J a b mu (hmu.mono fun _ hp => hp.1)
  have hK : Integrable f (K ∘ₘ mu) :=
    entranceSlabTerminal_quadratic_integrable hH hLE hlam hLam A c J b mu
  have hG : Integrable g (G ∘ₘ mu) := visitCoefficient_integrable hlam A _
  have hiK : Integrable (fun p => ∫ q, f q ∂K p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hK
    simpa only [Kernel.const_apply] using hK.integral_comp
  have hiG : Integrable (fun p => ∫ q, g q ∂G p) mu := by
    rw [Measure.comp_eq_comp_const_apply] at hG
    simpa only [Kernel.const_apply] using hG.integral_comp
  have hp : f =ᵐ[mu] fun p => (∫ q, f q ∂K p) + ∫ q, g q ∂G p := by
    filter_upwards [hmu] with p hp
    exact entranceSlabQuadratic_closed_point_identity
      hH hLE hlam hLam A c J b hJ p hp.2.1 hp.2.2
  change (∫ p, f p ∂mu) = (∫ q, f q ∂K ∘ₘ mu) + ∫ q, g q ∂G ∘ₘ mu
  rw [integral_congr_ae hp, integral_add hiK hiG]
  rw [nested_integral_bind mu K K.measurable f hK,
    nested_integral_bind mu G G.measurable g hG]

/-- The exact source quadratic bounds starts by their actual terminal and clipped occupation. -/
theorem entranceSlabQuadratic_mass_bound
    (hJ : closure c.active ⊆ J.carrier) (mu : Measure Point) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ p ∂mu, a ≤ p.time ∧ p.time ≤ b ∧ p.velocity 0 ∈ closure c.entrance) :
    5 * c.r ^ 2 / 16 * (mu univ).toReal ≤
      9 * c.r ^ 2 / 16 *
        (mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)
          {q | q.velocity 0 ∈ c.active}).toReal +
      2 * Lam *
        ((enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ mu)
          univ).toReal := by
  have : IsFiniteMeasure
      (enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ mu) :=
    entranceSlabGreen_isFiniteMeasure hH hLE hlam hLam A c J a b mu
      (hmu.mono fun _ hp => hp.1)
  have hi := entranceSlabQuadratic_integrated_identity hH hLE hlam hLam A c J a b hJ mu
    (hmu.mono fun _ hp => ⟨hp.1, hp.2.1, by
      rw [visitActiveUnion_carrier]
      have hv := enlarged_closedEntrance_subset_active c hp.2.2
      exact ⟨hv, hJ (subset_closure hv)⟩⟩)
  have hm := entranceSlabQuadratic_mass_lower c mu (hmu.mono fun _ hp => hp.2.2)
  rw [hi] at hm
  have ht' := entranceSlabQuadratic_integral_le_active c
    (mu.bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b))
    (entranceSlabTerminal_quadratic_integrable hH hLE hlam hLam A c J b mu)
  exact hm.trans (add_le_add ht' (visitCoefficient_integral_le hlam A _))

end

/-- Finite canonical slab counts satisfy the source quadratic estimate without a past-mass term. -/
theorem entranceSlabQuadratic_partial_mass_bound
    (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement)
    {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam)
    (A : SmoothAutonomous lam Lam) (c : Clock) (J : Interval) (s T : ℝ)
    (P : Point) (hs : s ≤ P.time) (hT : P.time < T)
    (hJ : closure c.active ⊆ J.carrier) (a b : ℝ) (N : ℕ) :
    let mu := fun n => (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).restrict
      {p | p.time ∈ Ioc a b}
    5 * c.r ^ 2 / 16 * (∑ n ∈ range N, (mu n univ).toReal) ≤
      9 * c.r ^ 2 / 16 * (∑ n ∈ range N,
        ((mu n).bind (enlargedActiveTerminalFamily hH hLE hlam hLam A c J b)
          {q | q.velocity 0 ∈ c.active}).toReal) +
      2 * Lam * (∑ n ∈ range N,
        ((enlargedVisitGreenKernel hH hLE hlam hLam A (visitActiveUnion c J) b ∘ₘ mu n)
          univ).toReal) := by
  dsimp only
  let mu := fun n => (enlargedVisitEntrance hH hLE hlam hLam A c J s T P n).restrict
    {p | p.time ∈ Ioc a b}
  have hm (n : ℕ) : ∀ᵐ p ∂mu n,
      a ≤ p.time ∧ p.time ≤ b ∧ p.velocity 0 ∈ closure c.entrance := by
    have hv : ∀ᵐ p ∂mu n, p.velocity 0 ∈ closure c.entrance :=
      ((enlargedVisitEntrance_ae_support
      hH hLE hlam hLam A c J s T P hs hT n).mono fun _ hp => hp.2.2).filter_mono
        (ae_mono Measure.restrict_le_self)
    have ht : ∀ᵐ p ∂mu n, p.time ∈ Ioc a b :=
      ae_restrict_mem (measurableSet_Ioc.preimage continuous_time.measurable)
    filter_upwards [ht, hv] with p hp hvel
    exact ⟨hp.1.le, hp.2, hvel⟩
  have h := sum_le_sum (s := range N) (fun n _ =>
    entranceSlabQuadratic_mass_bound hH hLE hlam hLam A c J a b hJ (mu n) (hm n))
  simpa only [mul_sum, sum_add_distrib] using h
end

/-- The slab constant depends only on the upper ellipticity bound. -/
def entranceSlabConstant (Lam : ℝ) : ℝ := 9 / 5 + 32 * Lam / 5

/-- The source slab constant is strictly positive for positive ellipticity. -/
theorem entranceSlabConstant_pos {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) :
    0 < entranceSlabConstant Lam := by
  have hL := hlam.trans_le hLam
  unfold entranceSlabConstant
  positivity

/-- Dividing the source quadratic inequality gives its radius-normalized slab estimate. -/
theorem entranceSlab_mass_arithmetic {r Lam M p g : ℝ}
    (hr : 0 < r) (hLam : 0 ≤ Lam) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hM : 5 * r ^ 2 / 16 * M ≤ 9 * r ^ 2 / 16 * p + 2 * Lam * g) :
    M ≤ entranceSlabConstant Lam * (p + r ^ (-2 : ℤ) * g) := by
  have hinv : r ^ (-2 : ℤ) = 1 / r ^ 2 := by
    norm_num only [zpow_neg, zpow_ofNat, one_div]
  rw [hinv]
  have hd : M ≤ (9 * r ^ 2 / 16 * p + 2 * Lam * g) / (5 * r ^ 2 / 16) :=
    (le_div_iff₀ (by positivity : 0 < 5 * r ^ 2 / 16)).mpr
      (by simpa only [mul_comm] using hM)
  have he : (9 * r ^ 2 / 16 * p + 2 * Lam * g) / (5 * r ^ 2 / 16) =
      9 / 5 * p + (32 * Lam / 5) * (1 / r ^ 2 * g) := by
    field_simp
    ring
  rw [he] at hd
  have hC1 : (9 / 5 : ℝ) ≤ entranceSlabConstant Lam := by
    unfold entranceSlabConstant
    exact le_add_of_nonneg_right (by positivity)
  have hC2 : 32 * Lam / 5 ≤ entranceSlabConstant Lam := by
    unfold entranceSlabConstant
    exact le_add_of_nonneg_left (by norm_num)
  exact hd.trans (by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hC1 hp)
      (mul_le_mul_of_nonneg_right hC2 (by positivity)))

section
open Set MeasureTheory ProbabilityTheory HypoellipticAleksandrov
section
variable (hH : HormanderHypoellipticityStatement) (hLE : LiebermanEllipsoidDirichletStatement) {lam Lam : ℝ} (hlam : 0 < lam) (hLam : lam ≤ Lam) (A : SmoothAutonomous lam Lam) (H : FiniteIntervalUnion) (b T : ℝ) (hBT : b ≤ T) (p : Point)
include hBT

/-- Componentwise finite-union Green measures retain the exact physical horizon restriction. -/
theorem entranceSlab_unionGreen_horizon_restrict (hb : p.time < b) (hv : p.velocity 0 ∈ H.carrier) :
    finiteUnionGreen hH hLE hlam hLam A H b (enlargedVisitPole H b ⟨p, hb, hv⟩) =
      (finiteUnionGreen hH hLE hlam hLam A H T
        (enlargedVisitPole H T ⟨p, hb.trans_le hBT, hv⟩)).restrict {q | q.time < b} := by
  let ep := enlargedVisitPole H T ⟨p, hb.trans_le hBT, hv⟩
  let i := finiteUnionPoleIndex H T ep
  let e := stripPoleInfinite (H.component i) T (finiteUnionComponentPole H T ep)
  have he : enlargedVisitPole H b ⟨p, hb, hv⟩ =
      componentPoleInclusion H i b (stripPoleFinite (H.component i) e b hb) :=
    Subtype.ext rfl
  rw [he, finiteUnionGreen_component]
  change stripGreen hH hLE hlam hLam A (H.component i) b
      (stripPoleFinite (H.component i) e b hb) =
    (stripGreen hH hLE hlam hLam A (H.component i) T
      (stripPoleFinite (H.component i) e T (hb.trans_le hBT))).restrict {q | q.time < b}
  rw [stripGreen_finite_restrict_infinite hH hLE hlam hLam A (H.component i) e b hb,
    stripGreen_finite_restrict_infinite hH hLE hlam hLam A (H.component i) e T
      (hb.trans_le hBT),
    Measure.restrict_restrict (isOpen_lt continuous_time continuous_const).measurableSet,
    inter_eq_left.mpr (fun _ hq => hq.trans_le hBT)]

/-- Clipping a Green kernel at `b` only removes occupation after `b`. -/
theorem entranceSlab_greenKernel_horizon_le :
    enlargedVisitGreenKernel hH hLE hlam hLam A H b p ≤
      (enlargedVisitGreenKernel hH hLE hlam hLam A H T p).restrict {q | q.time < b} := by
  classical
  by_cases hp : p ∈ enlargedVisitPoleSet H b
  · have hpT : p ∈ enlargedVisitPoleSet H T := ⟨hp.1.trans_le hBT, hp.2⟩
    change (if h : p ∈ enlargedVisitPoleSet H b then
      finiteUnionGreen hH hLE hlam hLam A H b (enlargedVisitPole H b ⟨p, h⟩) else 0) ≤
      (if h : p ∈ enlargedVisitPoleSet H T then
        finiteUnionGreen hH hLE hlam hLam A H T (enlargedVisitPole H T ⟨p, h⟩)
          else 0).restrict {q | q.time < b}
    rw [dite_eq_left hp, dite_eq_left hpT]
    exact (entranceSlab_unionGreen_horizon_restrict
      hH hLE hlam hLam A H b T hBT p hp.1 hp.2).le
  · have hz : enlargedVisitGreenKernel hH hLE hlam hLam A H b p = 0 := by
      exact dite_eq_right hp
    rw [hz]
    exact Measure.zero_le _
end

end

end HypoellipticAleksandrov.KineticAleksandrov.Autonomous
