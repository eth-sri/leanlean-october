module

public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.TerminalPointValue
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.WeakCompactLocal
public import Mathlib.Topology.Algebra.Indicator
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace HypoellipticAleksandrov.KineticAleksandrov
open PDE
open Function Metric Filter
open scoped Topology
open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic Set

section
variable {n : ℕ}

/-- A weighted terminal error between two classical solutions propagates to every
point of the earlier closed cylinder. The first solution may end at a later time. -/
theorem classical_intermediate_sub_le_growth {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {r τ δ : ℝ} (hrτ : r ≤ τ) (hδ : 0 ≤ δ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b r G v)
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      u p - v p ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      u p - v p ≤ δ *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) r p := by
  have hu' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hv' := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b r G v).2 hv
  let cg := growthConstant n Lam (vecEuclideanNorm (b 0)) Lb
  let Φ := growthBarrier (n := n) cg r
  have hcg : 0 ≤ cg := by
    dsimp [cg, growthConstant]
    have := vecEuclideanNorm_nonneg (b 0)
    positivity
  have hΦpos (p : KineticPoint n) : 0 ≤ Φ p := (growthBarrier_pos cg r p).le
  have hΦop (p : KineticPoint n) :
      viscousTransportedOperator B b 0 Φ p ≤ -Φ p :=
    viscousTransportedOperator_growthBarrier_le zero_le_one
      (fun t y z => (hB t y z).2) hb r p
  obtain ⟨C₁, _, hC₁⟩ := hu'.1
  obtain ⟨C₂, _, hC₂⟩ := hv'.1
  intro p₀ hp₀
  have hclosed (p : KineticPoint n) (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlater (p : KineticPoint n) (hp : p ∈ movingClosedSlab Ω γ p₀.time r) :
      p ∈ evolutionPastClosedCylinder Ω γ τ := ⟨hp.2.1.trans hrτ, hp.2.2⟩
  have hopen (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ r := ⟨hp.2.1, hp.2.2⟩
  have hlateopen (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :
      p ∈ evolutionPastOpenCylinder Ω γ τ := ⟨hp.2.1.trans_le hrτ, hp.2.2⟩
  have hureg (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :=
    hu'.isSliceRegularAt hΩ hγ (hlateopen p hp)
  have hvreg (p : KineticPoint n) (hp : p ∈ movingActiveSlab Ω γ p₀.time r) :=
    hv'.isSliceRegularAt hΩ hγ (hopen p hp)
  have hmax := growth_comparison hΩ hγ hlam hB hb (le_refl 0) zero_le_one
    (a := p₀.time) (T := r) (u := fun p => u p - v p - δ * Φ p)
    ?_ ?_ ?_ ?_ ?_ ?_ p₀ ⟨le_rfl, hp₀.1, hp₀.2⟩
  · linarith only [hmax]
  · refine ⟨C₁ + C₂, fun p hp => ?_⟩
    have h₁ := (abs_le.mp (hC₁ p (hlater p hp))).2
    have h₂ := (abs_le.mp (hC₂ p (hclosed p hp))).1
    have hnon := mul_nonneg hδ (hΦpos p)
    linarith
  · exact ((hu'.2.1.mono (fun p hp => hlater p hp)).sub
      (hv'.2.1.mono (fun p hp => hclosed p hp))).sub
      ((continuous_const.mul (continuous_growthBarrier cg r)).continuousOn)
  · intro p hp
    exact ((hureg p hp).sub (hvreg p hp)).sub
      ((isSliceRegularAt_growthBarrier cg r p).const_mul δ)
  · intro p hp
    rw [viscousTransportedOperator_sub ((hureg p hp).sub (hvreg p hp))
        ((isSliceRegularAt_growthBarrier cg r p).const_mul δ),
      viscousTransportedOperator_sub (hureg p hp) (hvreg p hp),
      hu'.2.2.2.1 p (hlateopen p hp), hv'.2.2.2.1 p (hopen p hp),
      viscousTransportedOperator_const_mul δ (isSliceRegularAt_growthBarrier cg r p)]
    have hnon := mul_nonpos_of_nonneg_of_nonpos hδ
      ((hΦop p).trans (neg_nonpos.mpr (hΦpos p)))
    linarith only [hnon]
  · intro p hp ht
    have he := hterm p ⟨ht, ht ▸ hp.2.2⟩
    have hg := one_add_radialSq_le_growthBarrier hcg hp.2.1
    have hbound := he.trans (mul_le_mul_of_nonneg_left hg hδ)
    linarith
  · intro p hp hfr
    rw [hu'.2.2.2.2.2 p ⟨hp.2.1.trans hrτ, hfr⟩,
      hv'.2.2.2.2.2 p ⟨hp.2.1, hfr⟩, sub_self]
    exact sub_nonpos.mpr (mul_nonneg hδ (hΦpos p))

/-- Absolute weighted terminal errors propagate under the same Euclidean growth barrier. -/
theorem classical_intermediate_abs_sub_le_growth {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b)
    {r τ δ : ℝ} (hrτ : r ≤ τ) (hδ : 0 ≤ δ)
    {F G : BoundedBorel (EvolutionAmbientState n)} {u v : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hv : IsClassicalTerminalSolution Ω γ B b r G v)
    (hterm : ∀ p ∈ evolutionTerminalClosure Ω γ r,
      |u p - v p| ≤ δ * (1 + radialSq p)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ r,
      |u p - v p| ≤ δ *
        growthBarrier (growthConstant n Lam (vecEuclideanNorm (b 0)) Lb) r p := by
  have hupper := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ hu hv
    (fun p hp => (le_abs_self _).trans (hterm p hp))
  have hlower := classical_intermediate_sub_le_growth hΩ hγ hlam hB hb hrτ hδ
    (hu.smul hΩ hγ (-1)) (hv.smul hΩ hγ (-1)) (fun p hp => by
      have hh := (abs_le.mp (hterm p hp)).1
      linarith only [hh])
  intro p hp
  have hh := hlower p hp
  exact abs_le.mpr ⟨by linarith only [hh], hupper p hp⟩

/-- A classical solution restricted to any earlier state slice is continuous on the
closed state fiber. -/
theorem IsClassicalTerminalSolution.continuousOn_slice {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r ≤ τ) :
    ContinuousOn (fun x : EvolutionAmbientState n => u ⟨r, x.1, x.2⟩)
      (closure (evolutionStateSet Ω γ r)) := by
  refine hu.2.1.comp
    (KineticPoint.continuous_mk continuous_const continuous_fst continuous_snd).continuousOn ?_
  intro x hx
  have hx' : x ∈ closure (movingDomain Ω γ r) ×ˢ (univ : Set (Vec n)) := by
    simpa only [evolutionStateSet, closure_prod_eq, closure_univ] using hx
  exact ⟨hrτ, hx'.1⟩

/-- Extending an intermediate slice by zero outside its state fiber is continuous. -/
theorem IsClassicalTerminalSolution.continuous_zeroExtended_slice {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r ≤ τ) :
    Continuous ((evolutionStateSet Ω γ r).indicator
      (fun x : EvolutionAmbientState n => u ⟨r, x.1, x.2⟩)) := by
  apply continuous_indicator ?_ (hu.continuousOn_slice hrτ)
  intro x hx
  have hx' : x ∈ frontier (movingDomain Ω γ r) ×ˢ (univ : Set (Vec n)) := by
    simpa only [evolutionStateSet, frontier_prod_univ_eq] using hx
  exact hu.2.2.2.2.2 ⟨r, x.1, x.2⟩ ⟨hrτ, hx'.1⟩

/-- A strictly earlier slice is smooth on the open state fiber. -/
theorem IsClassicalTerminalSolution.contDiffOn_slice {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r < τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EvolutionAmbientState n => u ⟨r, x.1, x.2⟩)
      (evolutionStateSet Ω γ r) := by
  exact hu.2.2.1.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    (fun x hx => ⟨hrτ, hx.1⟩)

end

/-- Multiplying an interior-smooth function by an interior-supported smooth cutoff gives
an ambient smooth function, irrespective of the original function outside the open set. -/
theorem contDiff_mul_of_tsupport_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {χ g : E → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (hs : tsupport χ ⊆ U) : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * g x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.mul (hg.contDiffAt (hU.mem_nhds (hs hx)))
  · have he : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have hz : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : E => (0 : ℝ)) x := contDiffAt_const
    apply hz.congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

/-- Sublevel sets of the quadratic norm weight are compact in finite dimension. -/
theorem isCompact_quadratic_weight_sublevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R : ℝ) : IsCompact {x : E | 1 + ‖x‖ ^ 2 ≤ R} := by
  apply (isCompact_closedBall (0 : E) (|R| + 1)).of_isClosed_subset
    (isClosed_le (continuous_const.add (continuous_norm.pow 2)) continuous_const)
  intro x hx
  rw [mem_closedBall_zero_iff]
  have hn := norm_nonneg x
  have hR := le_abs_self R
  have hs := sq_nonneg (‖x‖ - 1)
  have hr := abs_nonneg R
  have hx' : 1 + ‖x‖ ^ 2 ≤ R := hx
  nlinarith only [hn, hR, hs, hr, hx']

section
variable {n : ℕ}

/-- The quadratic ambient norm weight is bounded by the actual Euclidean state weight. -/
theorem quadratic_state_weight_le_radial (r : ℝ) (x : EvolutionAmbientState n) :
    1 + ‖x‖ ^ 2 ≤ 1 + radialSq (⟨r, x.1, x.2⟩ : KineticPoint n) := by
  have hcomponent (y : Vec n) : ‖y‖ ^ 2 ≤ vecNormSq y := by
    rw [← vecEuclideanNorm_sq]
    exact (sq_le_sq₀ (norm_nonneg _) (vecEuclideanNorm_nonneg _)).mpr
      (norm_le_vecEuclideanNorm y)
  have h₁ := hcomponent x.1
  have h₂ := hcomponent x.2
  rw [Prod.norm_def]
  dsimp only [radialSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h
  · rw [max_eq_right h]
    linarith only [h₂, vecNormSq_nonneg x.1]
  · rw [max_eq_left h]
    linarith only [h₁, vecNormSq_nonneg x.2]

/-- A strictly earlier classical slice has smooth compact interior approximants with
an arbitrarily small Euclidean weighted error and the same uniform bound. -/
theorem IsClassicalTerminalSolution.exists_compact_slice_approximation {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n}
    {B : FullKineticCoefficient n} {b : Vec n → Vec n}
    {τ r C ε : ℝ} {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hrτ : r < τ)
    (hC0 : 0 ≤ C) (hC : ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, |u p| ≤ C)
    (hε : 0 < ε) :
    ∃ G : BoundedBorel (EvolutionAmbientState n),
      IsSmoothCompactTerminalDatum Ω γ r G ∧ (∀ x, |G x| ≤ C) ∧
      ∀ p ∈ evolutionTerminalClosure Ω γ r,
        |u p - G (p.position, p.velocity)| ≤ ε * (1 + radialSq p) := by
  let U := evolutionStateSet Ω γ r
  let f : EvolutionAmbientState n → ℝ := fun x => u ⟨r, x.1, x.2⟩
  let g := U.indicator f
  have hU : IsOpen U := (isOpen_movingDomain hΩ r).prod isOpen_univ
  have hg : Continuous g := hu.continuous_zeroExtended_slice hrτ.le
  have hgb : ∀ x, |g x| ≤ C := by
    intro x
    dsimp only [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact hC ⟨r, x.1, x.2⟩ ⟨hrτ.le, subset_closure hx.1⟩
    · rw [indicator_of_notMem hx, abs_zero]
      exact hC0
  obtain ⟨χ, hχ, hc, hs, hr, herr⟩ := exists_smooth_cutoff_weighted_error hU g
    (fun x => 1 + ‖x‖ ^ 2) hg (continuous_const.add (continuous_norm.pow 2))
    (fun x => le_add_of_nonneg_right (sq_nonneg _))
    isCompact_quadratic_weight_sublevel (fun x hx => indicator_of_notMem hx f) hgb hε
  have heq : (fun x => χ x * g x) = (fun x => χ x * f x) := by
    funext x
    dsimp only [g]
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
    · have hz : χ x = 0 := notMem_support.mp
        (fun hxχ => hx (hs (subset_closure hxχ)))
      rw [hz, zero_mul, zero_mul]
  have hprod : ContDiff ℝ (⊤ : ℕ∞) (fun x => χ x * g x) := by
    rw [heq]
    exact contDiff_mul_of_tsupport_subset hU hχ (hu.contDiffOn_slice hrτ) hs
  have hbound : ∀ x, |χ x * g x| ≤ C := by
    intro x
    rw [abs_mul, abs_of_nonneg (hr x).1]
    exact (mul_le_mul_of_nonneg_right (hr x).2 (abs_nonneg _)).trans
      (by simpa only [one_mul] using hgb x)
  let G : BoundedBorel (EvolutionAmbientState n) :=
    ⟨fun x => χ x * g x, hprod.continuous.measurable, ⟨C, hC0, hbound⟩⟩
  refine ⟨G, ⟨hprod, hc.mul_right, tsupport_mul_subset_left.trans hs⟩, hbound, ?_⟩
  intro p hp
  have hgp : g (p.position, p.velocity) = u p := by
    dsimp only [g]
    by_cases hx : (p.position, p.velocity) ∈ U
    · rw [indicator_of_mem hx]
      change u ⟨r, p.position, p.velocity⟩ = u p
      congr 1
      exact KineticPoint.ext hp.1.symm rfl rfl
    · have hnot : p.position ∉ movingDomain Ω γ r :=
        fun hy => hx ⟨hy, mem_univ _⟩
      have hfr : p.position ∈ frontier (movingDomain Ω γ r) := by
        rw [(isOpen_movingDomain hΩ r).frontier_eq]
        exact ⟨hp.2, hnot⟩
      rw [indicator_of_notMem hx]
      exact (hu.2.2.2.2.2 p ⟨hp.1.trans_le hrτ.le, hp.1 ▸ hfr⟩).symm
  have hh := herr (p.position, p.velocity)
  rw [hgp] at hh
  have hw := quadratic_state_weight_le_radial r (p.position, p.velocity)
  have hpident : (⟨r, p.position, p.velocity⟩ : KineticPoint n) = p :=
    KineticPoint.ext hp.1.symm rfl rfl
  rw [hpident] at hw
  change |u p - χ (p.position, p.velocity) * g (p.position, p.velocity)| ≤ _
  rw [hgp]
  exact hh.trans (mul_le_mul_of_nonneg_left hw hε.le)

/-- The time-state set of interior terminal states is open for a continuous motion. -/
theorem isOpen_terminal_state_graph {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) :
    IsOpen {q : ℝ × EvolutionAmbientState n | q.2 ∈ evolutionStateSet Ω γ q.1} := by
  have hc : Continuous (fun q : ℝ × EvolutionAmbientState n => q.2.1 - γ q.1) :=
    (continuous_fst.comp continuous_snd).sub (hγ.comp continuous_fst)
  convert hΩ.preimage hc using 1
  ext q
  exact and_iff_left (mem_univ _ ) |>.trans mem_movingDomain_iff

/-- A compact interior terminal support remains interior for all nearby terminal times. -/
theorem IsCompact.eventually_subset_terminal_state {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ)
    {K : Set (EvolutionAmbientState n)} (hK : IsCompact K) {τ : ℝ}
    (hKT : K ⊆ evolutionStateSet Ω γ τ) :
    ∀ᶠ t in 𝓝 τ, K ⊆ evolutionStateSet Ω γ t := by
  apply hK.eventually_forall_of_forall_eventually
  intro x hx
  exact (isOpen_terminal_state_graph hΩ hγ).mem_nhds (hKT hx)

/-- The times at which a fixed compact set is an interior terminal support form an open set. -/
theorem IsCompact.isOpen_terminal_support_times {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ)
    {K : Set (EvolutionAmbientState n)} (hK : IsCompact K) :
    IsOpen {τ : ℝ | K ⊆ evolutionStateSet Ω γ τ} := by
  apply isOpen_iff_mem_nhds.mpr
  intro τ hτ
  exact IsCompact.eventually_subset_terminal_state hΩ hγ hK hτ


/-- A compact interior datum remains a valid terminal datum on a whole time window. -/
theorem IsSmoothCompactTerminalDatum.exists_terminal_window {Ω : Set (Vec n)} (hΩ : IsOpen Ω)
    {γ : ℝ → Vec n} (hγ : Continuous γ) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, dist t τ < δ →
      IsSmoothCompactTerminalDatum Ω γ t F := by
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp
    (IsCompact.eventually_subset_terminal_state hΩ hγ hF.2.1 hF.2.2)
  exact ⟨δ, hδ, fun t ht => ⟨hF.1, hF.2.1, hb ht⟩⟩

/-- If a fixed datum is supported inside every fiber of a slab, it vanishes on each
lateral frontier of that slab. -/
theorem terminalDatum_zero_lateral_of_support {Ω : Set (Vec n)} (hΩ : IsOpen Ω) {γ : ℝ → Vec n}
    {a T : ℝ} {F : BoundedBorel (EvolutionAmbientState n)}
    (hs : ∀ t ∈ Icc a T, tsupport F ⊆ evolutionStateSet Ω γ t) :
    ∀ p ∈ movingClosedSlab Ω γ a T,
      p.position ∈ frontier (movingDomain Ω γ p.time) → F (p.position, p.velocity) = 0 := by
  intro p hp hfr
  apply Function.notMem_support.mp
  intro hnon
  have hinside := hs p.time ⟨hp.1, hp.2.1⟩ (subset_closure hnon)
  rw [(isOpen_movingDomain hΩ p.time).frontier_eq] at hfr
  exact hfr.2 hinside.1

/-- The actual kinetic starting point of a valid evolution query. -/
def evolutionQueryPoint {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (q : EvolutionQuery Ω γ) : KineticPoint n := ⟨q.1.1, q.1.2.2.1, q.1.2.2.2⟩

/-- Extracting the actual starting point is continuous on the valid query subtype. -/
theorem continuous_evolutionQueryPoint {Ω : Set (Vec n)}
    {γ : ℝ → Vec n} : Continuous (@evolutionQueryPoint n Ω γ) := by
  exact KineticPoint.continuous_mk (continuous_fst.comp continuous_subtype_val)
    (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)))

end

section
section Outside

variable {n : ℕ} {Ω : Set (Vec n)} {γ : ℝ → Vec n}
  {B : FullKineticCoefficient n} {b : Vec n → Vec n} {τ : ℝ}

/-- Sums of smooth compactly supported terminal data are smooth compactly supported data. -/
theorem IsSmoothCompactTerminalDatum.add {F G : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hG : IsSmoothCompactTerminalDatum Ω γ τ G) :
    IsSmoothCompactTerminalDatum Ω γ τ (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1,
    (tsupport_add (F : EvolutionAmbientState n → ℝ) G).trans (union_subset hF.2.2 hG.2.2)⟩

/-- Real multiples of smooth compactly supported terminal data are such data. -/
theorem IsSmoothCompactTerminalDatum.smul (c : ℝ) {F : BoundedBorel (EvolutionAmbientState n)}
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    IsSmoothCompactTerminalDatum Ω γ τ (c • F) :=
  ⟨contDiff_const.smul hF.1, hF.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) (F : EvolutionAmbientState n → ℝ)).trans hF.2.2⟩

/-- Comparison of classical terminal solutions with ordered data. -/
theorem IsClassicalTerminalSolution.le_of_le {lam Lam : ℝ} (hΩ : IsOpen Ω)
    (hγ : Continuous γ) (hlam : 0 < lam) (hB : HasEverywhereLoewnerBounds lam Lam B)
    {Lb : ℝ} (hb : HasEuclideanLipschitzDrift Lb b)
    {F₁ F₂ : BoundedBorel (EvolutionAmbientState n)} {u₁ u₂ : KineticPoint n → ℝ}
    (h₁ : IsClassicalTerminalSolution Ω γ B b τ F₁ u₁)
    (h₂ : IsClassicalTerminalSolution Ω γ B b τ F₂ u₂)
    (hF : ∀ y z, y ∈ closure (movingDomain Ω γ τ) → F₁ (y, z) ≤ F₂ (y, z)) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, u₁ p ≤ u₂ p :=
  classical_comparison hΩ hγ hlam hB hb le_rfl zero_le_one
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₁ u₁).2 h₁)
    ((isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F₂ u₂).2 h₂) hF

end Outside

section EvolutionData

variable (n : ℕ) (hn : 1 ≤ n) (lam Lam m L_b : ℝ)
variable (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
variable (hm : 0 < m) (hmLb : m ≤ L_b)
variable (Ω : Set (Vec n)) (γ : ℝ → Vec n)
variable (B : FullKineticCoefficient n) (b : Vec n → Vec n)
variable (hΩ : IsAdmissibleEvolutionDomain Ω)
variable (hγ : IsContinuousPiecewiseC1 γ)
variable (hB_smooth : IsSmoothFullKineticCoefficient B)
variable (hB_symm : IsSymmetricFullKineticCoefficient B)
variable (hB_ell : HasEverywhereLoewnerBounds lam Lam B)
variable (hb_smooth : IsSmoothDrift b)
variable (hb_lipschitz : HasEuclideanLipschitzDrift L_b b)
variable (hb_coercive : HasUnitDirectionDriftCoercivity m b)
variable (hEx : ClassicalTerminalExistence Ω γ B b)
include hn hlam hlamLam hm hmLb hΩ hγ hB_smooth hB_symm hB_ell
include hb_smooth hb_lipschitz hb_coercive hEx

local notation "S" => terminalValue n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
  hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx

/-- The terminal point value is additive in the datum. -/
theorem terminalValue_add
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F G : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hG : IsSmoothCompactTerminalDatum Ω γ τ G) :
    S σ τ hστ p (F + G) (hF.add hG) = S σ τ hστ p F hF + S σ τ hστ p G hG := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  obtain ⟨v, hv, hv'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p G hG
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p (F + G)
    (hF.add hG) _ (IsClassicalTerminalSolution.add
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 hu hv)]
  simp only [hu', hv']

/-- The terminal point value is homogeneous in the datum. -/
theorem terminalValue_smul
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ) (c : ℝ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    S σ τ hστ p (c • F) (hF.smul c) = c * S σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p (c • F)
    (hF.smul c) _ (IsClassicalTerminalSolution.smul
      (isOpen_of_isAdmissibleEvolutionDomain hΩ) hγ.1 c hu)]
  simp only [hu']

/-- The terminal point value is nonnegative on nonnegative data. -/
theorem terminalValue_nonneg
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (hpos : ∀ q, 0 ≤ F q) :
    0 ≤ S σ τ hστ p F hF := by
  obtain ⟨u, hu, hu'⟩ := terminalValue_spec n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
  have h0 := IsClassicalTerminalSolution.smul (isOpen_of_isAdmissibleEvolutionDomain hΩ)
    hγ.1 0 hu
  have hle := IsClassicalTerminalSolution.le_of_le (isOpen_of_isAdmissibleEvolutionDomain hΩ)
    hγ.1 hlam hB_ell hb_lipschitz h0 hu (fun y z _ => by
      simpa using hpos (y, z)) _ (mk_mem_evolutionPastClosedCylinder hστ p)
  rw [← hu']
  simpa using hle

/-- The terminal point value is bounded by every uniform bound of the datum. -/
theorem abs_terminalValue_le
    (σ τ : ℝ) (hστ : σ ≤ τ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) (C : ℝ) (hC : 0 ≤ C)
    (hFC : ∀ q, |F q| ≤ C) :
    |S σ τ hστ p F hF| ≤ C := by
  obtain ⟨u, hu, hbd, -⟩ := hEx τ F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF u hu]
  exact hbd C hC hFC _ (mk_mem_evolutionPastClosedCylinder hστ p)

/-- At equal times the terminal point value is the datum itself. -/
theorem terminalValue_self
    (σ : ℝ) (p : EvolutionState Ω γ σ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ σ F) :
    S σ σ le_rfl p F hF = F p.1 := by
  obtain ⟨u, hu, -, -⟩ := hEx σ F hF
  rw [terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
    hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ σ le_rfl p F hF
    u hu]
  exact hu.2.2.2.2.1 ⟨σ, p.1.1, p.1.2⟩ ⟨rfl, subset_closure p.2.1⟩

/-- The terminal point value is continuous in the source state. -/
theorem continuous_terminalValue_source
    (σ τ : ℝ) (hστ : σ ≤ τ)
    (F : BoundedBorel (EvolutionAmbientState n))
    (hF : IsSmoothCompactTerminalDatum Ω γ τ F) :
    Continuous (fun p : EvolutionState Ω γ σ => S σ τ hστ p F hF) := by
  obtain ⟨u, hu, -, -⟩ := hEx τ F hF
  have hfun : (fun p : EvolutionState Ω γ σ => S σ τ hστ p F hF) =
      fun p => u ⟨σ, p.1.1, p.1.2⟩ := by
    funext p
    exact terminalValue_eq_of_solution n hn lam Lam m L_b hlam hlamLam hm hmLb Ω γ B b
      hΩ hγ hB_smooth hB_symm hB_ell hb_smooth hb_lipschitz hb_coercive hEx σ τ hστ p F hF
      u hu
  rw [hfun]
  have hm : Continuous (fun p : EvolutionState Ω γ σ =>
      (⟨σ, p.1.1, p.1.2⟩ : KineticPoint n)) :=
    KineticPoint.continuous_mk continuous_const
      (continuous_fst.comp continuous_subtype_val) (continuous_snd.comp continuous_subtype_val)
  exact hu.2.1.comp_continuous hm (fun p => mk_mem_evolutionPastClosedCylinder hστ p)

end EvolutionData
end

section
variable {n : ℕ}

/-- A classical terminal solution with nonnegative datum is nonnegative on the past closed
cylinder. -/
theorem IsClassicalTerminalSolution.nonneg_of_nonneg {Ω : Set (Vec n)} {γ : ℝ → Vec n}
    (hΩ : IsOpen Ω) (hγ : Continuous γ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u) (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω γ τ, 0 ≤ u p := by
  intro p hp
  have h0 := IsClassicalTerminalSolution.smul hΩ hγ 0 hu
  have hle := IsClassicalTerminalSolution.le_of_le hΩ hγ hlam hB hb h0 hu
    (fun y z _ => by simpa using hF (y, z)) p hp
  simpa using hle

/-- A solution on a moving subdomain is dominated by the solution on the large domain with the
same nonnegative datum. -/
theorem classical_le_of_subdomain {Ω Ω' : Set (Vec n)} {γ γ' : ℝ → Vec n}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hγ : Continuous γ) (hγ' : Continuous γ')
    (hsub : ∀ σ, movingDomain Ω' γ' σ ⊆ movingDomain Ω γ σ) {lam Lam : ℝ} (hlam : 0 < lam)
    {B : FullKineticCoefficient n} (hB : HasEverywhereLoewnerBounds lam Lam B) {Lb : ℝ}
    {b : Vec n → Vec n} (hb : HasEuclideanLipschitzDrift Lb b) {τ : ℝ}
    {F : BoundedBorel (EvolutionAmbientState n)} {u u' : KineticPoint n → ℝ}
    (hu : IsClassicalTerminalSolution Ω γ B b τ F u)
    (hu' : IsClassicalTerminalSolution Ω' γ' B b τ F u') (hF : ∀ q, 0 ≤ F q) :
    ∀ p ∈ evolutionPastClosedCylinder Ω' γ' τ, u' p ≤ u p := by
  have hnn := hu.nonneg_of_nonneg hΩ hγ hlam hB hb hF
  have hcl : ∀ t, closure (movingDomain Ω' γ' t) ⊆ closure (movingDomain Ω γ t) :=
    fun t => closure_mono (hsub t)
  have hu0 := (isClassicalViscousTerminalSolution_zero_iff Ω γ B b τ F u).2 hu
  have hu0' := (isClassicalViscousTerminalSolution_zero_iff Ω' γ' B b τ F u').2 hu'
  have hslab' : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hslab : ∀ a, movingClosedSlab Ω' γ' a τ ⊆ evolutionPastClosedCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hcl _ hp.2.2⟩
  have hact' : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω' γ' τ :=
    fun a p hp => ⟨hp.2.1, hp.2.2⟩
  have hact : ∀ a, movingActiveSlab Ω' γ' a τ ⊆ evolutionPastOpenCylinder Ω γ τ :=
    fun a p hp => ⟨hp.2.1, hsub _ hp.2.2⟩
  obtain ⟨C', -, hC'⟩ := hu'.1
  obtain ⟨C, -, hC⟩ := hu.1
  intro p₀ hp₀
  have hp₀slab : p₀ ∈ movingClosedSlab Ω' γ' p₀.time τ := ⟨le_rfl, hp₀.1, hp₀.2⟩
  have hres := growth_comparison (a := p₀.time) (T := τ) (u := fun q => u' q - u q) hΩ' hγ'
    hlam hB hb le_rfl zero_le_one ?_ ?_ ?_ ?_ ?_ ?_ p₀ hp₀slab
  · linarith
  · refine ⟨C' + C, fun p hp => ?_⟩
    have h1 := hC' p (hslab' _ hp)
    have h2 := hC p (hslab _ hp)
    have := le_abs_self (u' p)
    have := neg_abs_le (u p)
    linarith
  · exact (hu0'.2.1.mono (hslab' _)).sub (hu0.2.1.mono (hslab _))
  · intro p hp
    exact (hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)).sub
      (hu0.isSliceRegularAt hΩ hγ (hact _ hp))
  · intro p hp
    have hr' := hu0'.isSliceRegularAt hΩ' hγ' (hact' _ hp)
    have hr := hu0.isSliceRegularAt hΩ hγ (hact _ hp)
    rw [viscousTransportedOperator_sub hr' hr, hu0'.2.2.2.1 p (hact' _ hp),
      hu0.2.2.2.1 p (hact _ hp)]
    simp
  · intro p hp hpT
    have hterm' : p ∈ evolutionTerminalClosure Ω' γ' τ := ⟨hpT, hpT ▸ hp.2.2⟩
    have hterm : p ∈ evolutionTerminalClosure Ω γ τ := ⟨hpT, hcl _ (hpT ▸ hp.2.2)⟩
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.1 p hterm', hu0.2.2.2.2.1 p hterm]
    simp
  · intro p hp hfr
    have hlat' : p ∈ evolutionLateralFrontier Ω' γ' τ := ⟨hp.2.1, hfr⟩
    show u' p - u p ≤ 0
    rw [hu0'.2.2.2.2.2 p hlat']
    have := hnn p (hslab _ hp)
    linarith
end

end HypoellipticAleksandrov.KineticAleksandrov
