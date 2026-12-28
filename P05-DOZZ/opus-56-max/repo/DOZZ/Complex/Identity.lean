module

public import DOZZ.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import DOZZ.Statements.Complex.ComplexPolydisc

@[expose] public noncomputable section

open Filter Topology Set

namespace DOZZ.Proofs

/-- Equal values on a real interval accumulate at its real center. -/
theorem frequently_eq_of_real_interval (a R : ℝ) (hR : 0 < R) (f g : ℂ → ℂ)
    (heq : ∀ x , |x - a| < R → f x = g x) :
    ∃ᶠ z in 𝓝[≠] a, f z = g z := by
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hV
  let δ := min ε R / 2
  have hδ : 0 < δ := half_pos (by positivity)
  have hδε : δ < ε := (half_lt_self (by positivity)).trans_le (by simp)
  refine ⟨(a + δ : ℝ), hball ⟨?_, ?_⟩, heq _ ?_⟩
  · simp_all [abs_of_pos hδ]
  · grind [Complex.ofReal_inj]
  grind

/-- Scalar holomorphic identity from the real diameter of a disk. -/
theorem eqOn_ball_of_real_interval {a R : ℝ} (hR : 0 < R) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball a R)) (hg : DifferentiableOn ℂ g (Metric.ball a R)) (heq : ∀ x , |x - a| < R → f x = g x) :
    EqOn f g (Metric.ball a R) :=
  (hf.analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hR) (frequently_eq_of_real_interval a R hR f g heq)

variable {N : ℕ} (a : Fin N → ℂ) (R : Fin N → ℝ)

/-- Coordinates in `S` are complex; the other coordinates stay real. -/
def mixedCoordinates {N : ℕ} (S : Finset (Fin N)) (z : Fin N → ℂ) (x : Fin N → ℝ) :
    Fin N → ℂ := fun i => if i ∈ S then z i else (x i : ℂ)

/-- Scalar identity, one coordinate at a time, fills a real-centered polydisc.

The induction is over a finite set of already complexified coordinates. At
its empty stage the hypothesis supplies equality. At an insertion stage,
the old equality gives equality on the real diameter of the new coordinate
disk; scalar identity gives equality on the whole disk. The final stage is
all coordinates, including the empty family in dimension zero.
-/
theorem eqOn_polydisc_of_real_box {a : Fin N → ℝ} (hR : ∀ i, 0 < R i) {f g : (Fin N → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (complexPolydisc (fun i => (a i)) R)) (hg : DifferentiableOn ℂ g (complexPolydisc (fun i => (a i)) R)) (heq : ∀ x : Fin N → ℝ, (∀ i, |x i - a i| < R i) →
      f (fun i => (x i)) = g (fun i => (x i))) :
    EqOn f g (complexPolydisc (fun i => (a i)) R) := by
  classical
  intro z hz
  have hmix S : ∀ x : Fin N → ℝ,
      (∀ i, |x i - a i| < R i) →
      f (mixedCoordinates S z x) = g (mixedCoordinates S z x) := by
    induction S using Finset.induction_on with
    | empty =>
        assumption
    | @insert i S hi hS =>
        intro x hx
        let y := mixedCoordinates S z x
        have hmap : MapsTo .. :=
          fun w =>  show ∀ (hw : w ∈ Metric.ball ((fun i => ↑(a i)) i) (R i)), Function.update y i w ∈ complexPolydisc (fun i => ↑(a i)) R by
            intro hw j
            by_cases hj : j = i
            · grind [Metric.mem_ball, dist_eq_norm]
            · simpa only [Function.update_of_ne hj] using (show mixedCoordinates S z x ∈ complexPolydisc _ R by
          intro i
          by_cases hi : i ∈ S
          · simpa [mixedCoordinates, hi] using hz i
          · simpa [mixedCoordinates, hi, ← Complex.ofReal_sub] using hx i) j 
        have hupdate : DifferentiableOn ℂ (Function.update y i)
            (Metric.ball (a i) (R i)) :=
          fun w _ => (hasFDerivAt_update ..).differentiableAt.differentiableWithinAt
        have hid := eqOn_ball_of_real_interval (hR i) (hf.comp hupdate hmap) (hg.comp hupdate hmap) (by
            intro w hw
            have hid := hS (Function.update x i w) (by grind)
            rw [show mixedCoordinates S z (Function.update x i w) = Function.update (mixedCoordinates S z x) i w by
                grind [mixedCoordinates]] at hid
            assumption) (show z i ∈ Metric.ball _ _ by
            simpa only [Metric.mem_ball, dist_eq_norm] using hz i)
        rw [show ∀ (S : Finset _) (z : Fin N → ℂ) (x : Fin N → ℝ) (i : Fin N), mixedCoordinates (insert i S) z x = Function.update (mixedCoordinates S z x) i (z i) by
            grind [mixedCoordinates]]
        assumption
  have hall : mixedCoordinates Finset.univ z a = z := by
    funext i
    simp [mixedCoordinates]
  grind

/-- The open polydisc is contained in the product of its closed coordinate disks. -/
theorem complexPolydisc_subset_closed_pi :
    complexPolydisc a R ⊆ Set.pi Set.univ  fun i => Metric.closedBall (a i) (R i)  := by
  intro z hz i _
  simpa only [Metric.mem_closedBall, dist_eq_norm] using (hz i).le

/-- The product of closed coordinate disks is compact in the finite product topology. -/
theorem isCompact_closed_pi :
    IsCompact (Set.pi Set.univ  fun i => Metric.closedBall (a i) (R i) ) :=
  isCompact_univ_pi fun i => isCompact_closedBall _ _

/-- An open neighborhood contains a compact closed polydisc and its open interior.

The closed contour must lie in the domain before applying Cauchy integration.
The half-radius choice retains a strict margin at every coordinate. It also
avoids choosing a minimum over coordinates, so it applies in dimension zero.
-/
theorem exists_closed_polydisc_subset_open (U : Set (Fin N → ℂ)) (hU : IsOpen U) (ha : a ∈ U) :
    ∃ R , (∀ i, 0 < R i) ∧
      Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U ∧
      complexPolydisc a R ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds ha)
  let R : Fin N → ℝ := fun _ => ε / 2
  have hclosed  :=
    (show Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ Metric.ball a ε by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
      intro i
      exact (show ‖z i - a i‖ ≤ R i by simp_all [dist_eq_norm] ).trans_lt ((fun _ => half_lt_self hε) i)).trans hball
  exact ⟨R, fun _ => half_pos hε, hclosed, (complexPolydisc_subset_closed_pi ..).trans hclosed⟩

end DOZZ.Proofs
