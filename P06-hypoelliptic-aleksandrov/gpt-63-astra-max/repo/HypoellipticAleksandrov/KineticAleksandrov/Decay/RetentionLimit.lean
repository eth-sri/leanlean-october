module

public import HypoellipticAleksandrov.KineticAleksandrov.Decay.BlockInterior
public import HypoellipticAleksandrov.KineticAleksandrov.Decay.MaxPrincipleStrict
public import HypoellipticAleksandrov.KineticAleksandrov.Evolution.BarrierSet
public import HypoellipticAleksandrov.KineticAleksandrov.SectionTwo.Uniqueness
public import HypoellipticAleksandrov.Parabolic.MovingLensSign
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Strict terminal perturbation of the transported operator

The perturbation changes only the first time derivative. In particular it
requires no mixed or second time derivative.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.KineticAleksandrov.Decay

open HypoellipticAleksandrov HypoellipticAleksandrov.Parabolic

section
variable {d : ℕ}

/-- Subtract a positive affine function of remaining time. -/
def maximumTerminalTilt (u : KineticPoint d → ℝ) (ε T : ℝ) :
    KineticPoint d → ℝ := fun p => u p - ε * (T - p.time)

/-- The terminal perturbation strictly increases the transported operator by ε. -/
theorem transportedForwardOperator_maximumTerminalTilt
    (B : FullKineticCoefficient d) b
    {u} {p}
    (hu : DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time)
    ε T :
    transportedForwardOperator B b (maximumTerminalTilt u ε T) p =
      transportedForwardOperator B b u p + ε := by
  rw [transportedForwardOperator_apply, transportedForwardOperator_apply,
    show kineticTimeDerivative (maximumTerminalTilt u ε T) p = kineticTimeDerivative u p + ε from by
        have hd : HasDerivAt (maximumTerminalTilt u ε T ⟨·, p.position, p.velocity⟩)
            (kineticTimeDerivative u p + ε) p.time := by
          convert hu.hasDerivAt.sub
            ((hasDerivAt_const (x := p.time) (c := ε)).mul
              ((hasDerivAt_const (x := p.time) (c := T)).sub (hasDerivAt_id p.time))) using 1
          all_goals simp only [maximumTerminalTilt, kineticTimeDerivative, Pi.sub_def,
            Pi.mul_def, id_eq] <;> ring
        exact hd.deriv,
    show diffusedHessian (maximumTerminalTilt u ε T) p = diffusedHessian u p from by
        have heq : (fun y => kineticPositionGradient
            (maximumTerminalTilt u ε T) ⟨p.time, y, p.velocity⟩) =
            fun y => kineticPositionGradient u ⟨p.time, y, p.velocity⟩ := by
          funext y
          ext i
          exact congrArg (fun L : PDE.Vec d →L[ℝ] ℝ => L (PDE.basisVec i))
            (fderiv_sub_const (ε * (T - p.time)))
        unfold diffusedHessian
        rw [heq], (show kineticVelocityGradient (maximumTerminalTilt u ε T) p = kineticVelocityGradient u p from by
        ext i
        exact congrArg (fun L : PDE.Vec d →L[ℝ] ℝ => L (PDE.basisVec i))
          (fderiv_sub_const (ε * (T - p.time))))]
  ring

end

open Set

/-!
# Moving-domain comparison away from the initial time

An affine terminal perturbation reduces the weak operator inequality to strict
maximum exclusion. No derivative at the initial or terminal time is assumed.
-/

/-- Moving-domain comparison at every strictly later time. -/
theorem nonpos_at_later_time_maximumClosedTube {d}
    {Ω} {γ} {a b}
    {B} {drift}
    {u}
    (hΩ : IsOpen Ω) (hcΩ : IsCompact (closure Ω))
    (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    (hreg : ∀ p ∈ maximumOpenTube Ω γ a b,
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : ∀ p ∈ maximumOpenTube Ω γ a b,
      (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ maximumOpenTube Ω γ a b, 0 ≤ transportedForwardOperator B drift u p)
    (hterminal : ∀ p ∈ maximumClosedTube Ω γ a b, p.time = b → u p ≤ 0)
    (hlateral : ∀ p ∈ maximumClosedTube Ω γ a b,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0)
    {q : KineticPoint d} (hq : q ∈ maximumClosedTube Ω γ a b) (ht : a < q.time) :
    u q ≤ 0 := by
  by_cases hqb : q.time = b
  · exact hterminal q hq hqb
  by_contra hnot
  let ε := u q / (2 * (b - q.time))
  have hε : 0 < ε := div_pos (lt_of_not_ge hnot) (mul_pos (by norm_num) (sub_pos.mpr (lt_of_le_of_ne hq.1.2 hqb)))
  let w := maximumTerminalTilt u ε b
  have hwle : ∀ p ∈ maximumClosedTube Ω γ a b, w p ≤ u p := by
    intro p hp
    exact sub_le_self _ (mul_nonneg hε.le (sub_nonneg.mpr hp.1.2))
  have hwStrict : ∀ p ∈ maximumOpenTube Ω γ a b,
      0 < transportedForwardOperator B drift w p := by
    intro p hp
    rw [transportedForwardOperator_maximumTerminalTilt B drift (hreg p hp).1]
    exact add_pos_of_nonneg_of_pos (hsub p hp) hε
  have hresult := nonpos_on_inset_maximumClosedTube_of_strict hΩ hcΩ
    (show a < (a + q.time) / 2 by linarith) hγ
      (hu.sub (continuousOn_const.mul (continuousOn_const.sub continuous_time.continuousOn))) (by
      rcases hcontrol with hi | hn
      · left
        intro p hp z
        dsimp
        rw [hi p hp z]
      · right
        intro M
        obtain ⟨R, hR, hb⟩ := hn M
        exact ⟨R, hR, fun p hp hz => (hwle p hp).trans (hb p hp hz)⟩) (by
          intro p hp
          obtain ⟨ht, hv, hz⟩ := hreg p hp
          dsimp [w, maximumTerminalTilt]
          refine ⟨?_, hv.sub contDiffAt_const, hz.sub_const (ε * (b - p.time))⟩
          exact ht.sub ((differentiableAt_const ε).mul
            ((differentiableAt_const b).sub differentiableAt_id))) hB hwStrict
    (fun p hp heq => (hwle p hp).trans (hterminal p hp heq))
    (fun p hp hf => (hwle p hp).trans (hlateral p hp hf))
    q ⟨⟨by linarith, hq.1.2⟩, hq.2⟩
  have heq : ε * (b - q.time) = u q / 2 := by
    dsimp [ε]
    field_simp
  change u q - ε * (b - q.time) ≤ 0 at hresult
  linarith

/-- Moving-domain comparison on the entire closed time slab, including its initial slice. -/
theorem nonpos_on_maximumClosedTube {d}
    {Ω} {γ} {a b}
    {B : FullKineticCoefficient d} {drift}
    {u}
    (hab : a < b) (hΩ : IsOpen Ω) (hcΩ : IsCompact (closure Ω))
    (hγ : ContinuousOn γ (Icc a b))
    (hu : ContinuousOn u (maximumClosedTube Ω γ a b))
    (hcontrol : IsTransportIndependentOn u (maximumClosedTube Ω γ a b) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ a b))
    (hreg : ∀ p ∈ maximumOpenTube Ω γ a b,
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (hB : ∀ p ∈ maximumOpenTube Ω γ a b,
      (B p.time p.position p.velocity).PosSemidef)
    (hsub : ∀ p ∈ maximumOpenTube Ω γ a b, 0 ≤ transportedForwardOperator B drift u p)
    (hterminal : ∀ p ∈ maximumClosedTube Ω γ a b, p.time = b → u p ≤ 0)
    (hlateral : ∀ p ∈ maximumClosedTube Ω γ a b,
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0)
 :
    ∀ q ∈ maximumClosedTube Ω γ a b, u q ≤ 0 := by
  intro q hq
  have hlater : ∀ {p}, p ∈ maximumClosedTube Ω γ a b →
      a < p.time → u p ≤ 0 :=
    fun {_} => nonpos_at_later_time_maximumClosedTube hΩ hcΩ hγ hu hcontrol
      hreg hB hsub hterminal hlateral
  by_cases hqa : q.time = a
  · let f : ℝ → KineticPoint d :=
      fun t => ⟨t, q.position - γ a + γ t, q.velocity⟩
    have hfmem : ∀ t ∈ Icc a b, f t ∈ maximumClosedTube Ω γ a b := by
      intro t ht
      refine ⟨ht, ?_⟩
      rw [mem_closure_movingDomain_iff]
      simpa [f, hqa] using
        mem_closure_movingDomain_iff.mp hq.2
    have hfa : f a = q := by
      simp [f, ← hqa]
    simpa [hfa] using (((hu.comp (by
      exact (KineticPoint.homeomorphProd d).symm.continuous.comp_continuousOn
        (continuousOn_id.prodMk ((continuousOn_const.add hγ).prodMk continuousOn_const))) hfmem) a ⟨le_rfl, hab.le⟩).mono Ioc_subset_Icc_self).closure_le (by
      rw [closure_Ioc hab.ne]
      exact ⟨le_rfl, hab.le⟩) continuousWithinAt_const
      (fun t ht => hlater (hfmem t ⟨ht.1.le, ht.2⟩) ht.1)
  · exact hlater hq (lt_of_le_of_ne hq.1.1 (Ne.symm hqa))

/-!
# Backward propagation over a finite time subdivision

Comparison is proved on the last pieces before the preceding piece. Their
closed initial slices supply its terminal inequality, including each junction.
-/

/-- Moving-domain comparison for a finite strict time subdivision. Derivatives
and the operator inequality are required only inside its open pieces. -/
theorem nonpos_on_piecewise_maximumClosedTube {d}
    {Ω} {γ}
    {B : FullKineticCoefficient d} {drift}
    {u}
    (hΩ : IsOpen Ω) (hcΩ : IsCompact (closure Ω)) n :
    ∀ (r : Fin (n + 2) → ℝ) (_ : StrictMono r)
    (_ : ContinuousOn γ (Icc (r 0) (r (Fin.last (n + 1)))))
    (_ : ContinuousOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))))
    (_ : IsTransportIndependentOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))))
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      (B p.time p.position p.velocity).PosSemidef)
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      0 ≤ transportedForwardOperator B drift u p)
    (_ : ∀ p ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))),
      p.time = r (Fin.last (n + 1)) → u p ≤ 0)
    (_ : ∀ p ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))),
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0),
    ∀ q ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))), u q ≤ 0 := by
  induction n with
  | zero =>
    intro r hr hγ hu hc hreg hB hsub ht hl
    exact nonpos_on_maximumClosedTube (hr (by decide)) hΩ hcΩ hγ hu hc
      (hreg 0) (hB 0) (hsub 0) ht hl
  | succ n ih =>
    intro r hr hγ hu hc hreg hB hsub ht hl
    let s : Fin (n + 2) → ℝ := fun i => r i.succ
    have htail : maximumClosedTube Ω γ (s 0) (s (Fin.last (n + 1))) ⊆
        maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 2))) := by
      intro p hp
      exact ⟨⟨(hr.monotone (Fin.zero_le _)).trans hp.1.1, hp.1.2⟩, hp.2⟩
    have htailResult := ih s (hr.comp Fin.strictMono_succ)
      (hγ.mono (Icc_subset_Icc (hr.monotone (Fin.zero_le _)) le_rfl))
      (hu.mono htail) (by
        rcases hc with hi | hn
        · exact Or.inl (fun p hp => hi p (htail hp))
        · right
          intro M
          obtain ⟨R, hR, hb⟩ := hn M
          exact ⟨R, hR, fun p hp => hb p (htail hp)⟩)
      (hreg ·.succ) (hB ·.succ) (hsub ·.succ)
      (fun p hp => ht p (htail hp)) (fun p hp => hl p (htail hp))
    have hhead : maximumClosedTube Ω γ (r 0) (s 0) ⊆
        maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 2))) := by
      intro p hp
      exact ⟨⟨hp.1.1, hp.1.2.trans (hr.monotone (Fin.le_last _))⟩, hp.2⟩
    have hheadResult := nonpos_on_maximumClosedTube
      (hr (show 0 < (0 : Fin (n + 2)).succ by simp)) hΩ hcΩ
      (hγ.mono (Icc_subset_Icc le_rfl (hr.monotone (Fin.le_last _))))
      (hu.mono hhead) (by
        rcases hc with hi | hn
        · exact Or.inl (fun p hp => hi p (hhead hp))
        · right
          intro M
          obtain ⟨R, hR, hb⟩ := hn M
          exact ⟨R, hR, fun p hp => hb p (hhead hp)⟩) (hreg 0) (hB 0) (hsub 0)
      (fun p hp heq => htailResult p
        ⟨⟨heq.ge, (hhead hp).1.2⟩, hp.2⟩)
      (fun p hp => hl p (hhead hp))
    intro q hq
    by_cases hqtime : q.time ≤ s 0
    · exact hheadResult q ⟨⟨hq.1.1, hqtime⟩, hq.2⟩
    · exact htailResult q ⟨⟨(lt_of_not_ge hqtime).le, hq.1.2⟩, hq.2⟩

/-!
# Maximum principle on a moving ball or bounded interval

This is the finite-subdivision maximum principle.
The theorem needs only continuous motion, slice regularity, and positive
semidefinite diffusion; the source's stronger hypotheses imply these directly.
The transported coordinate remains unrestricted throughout.
-/

/-- The source's bounded admissible domains have compact closure. -/
theorem isCompact_closure_of_maximumPrinciple_domain {d}
    {Ω}
    (hΩ : (∃ c R, 0 < R ∧ Ω = PDE.euclideanBall c R) ∨
      (∃ hd : d = 1, ∃ a b, a < b ∧ hd ▸ Ω = PDE.oneDimensionalAxisBox a b)) :
    IsCompact (closure Ω) := by
  rcases hΩ with ⟨c, R, hR, rfl⟩ | ⟨hd, a, b, hab, heq⟩
  · exact (Metric.isBounded_ball.subset (PDE.euclideanBall_subset_supBall hR)).isCompact_closure
  · cases hd
    have heq' := by simpa using heq
    rw [heq']
    exact (PDE.isBoundedDomain_axisBox (fun _ => a) (fun _ => b)).isBounded
      |>.isCompact_closure

/-- Maximum principle on the entire closed moving tube over a finite subdivision.
This includes initial, terminal, lateral, and subdivision slices. The source's
piecewise C¹ curve assumption can be weakened to continuity. -/
theorem movingDomain_maximumPrinciple {d}
    {Ω} {γ}
    {B} {drift}
    {u}
    (hΩ : (∃ c R, 0 < R ∧ Ω = PDE.euclideanBall c R) ∨
      (∃ hd : d = 1, ∃ a b, a < b ∧ hd ▸ Ω = PDE.oneDimensionalAxisBox a b))
    n :
    ∀ (r : Fin (n + 2) → ℝ) (_ : StrictMono r)
    (_ : ContinuousOn γ (Icc (r 0) (r (Fin.last (n + 1)))))
    (_ : ContinuousOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))))
    (_ : IsTransportIndependentOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))) ∨
      IsUniformlyNegAtInfinityOn u (maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1)))))
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      DifferentiableAt ℝ (fun t => u ⟨t, p.position, p.velocity⟩) p.time ∧
      ContDiffAt ℝ 2 (fun v => u ⟨p.time, v, p.velocity⟩) p.position ∧
      DifferentiableAt ℝ (fun z => u ⟨p.time, p.position, z⟩) p.velocity)
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      (B p.time p.position p.velocity).PosSemidef)
    (_ : ∀ i : Fin (n + 1), ∀ p ∈
      maximumOpenTube Ω γ (r i.castSucc) (r i.succ),
      0 ≤ transportedForwardOperator B drift u p)
    (_ : ∀ p ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))),
      p.time = r (Fin.last (n + 1)) → u p ≤ 0)
    (_ : ∀ p ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))),
      p.position ∈ frontier (movingDomain Ω γ p.time) → u p ≤ 0),
    ∀ q ∈ maximumClosedTube Ω γ (r 0) (r (Fin.last (n + 1))), u q ≤ 0 :=
      nonpos_on_piecewise_maximumClosedTube (isOpen_of_isAdmissibleEvolutionDomain (Or.inr hΩ))
        (isCompact_closure_of_maximumPrinciple_domain hΩ) n

open Filter
open scoped Topology

/-!
# Polynomial retention barriers

Positive-part powers have vanishing jets at their gluing point.
-/

private def positivePower (N : ℕ) (x : ℝ) : ℝ := (max x 0) ^ N

section
variable {N : ℕ} (hN : 2 ≤ N)
include hN

private theorem positivePower_derivative x :
    HasDerivAt (positivePower N) (N * positivePower (N - 1) x) x := by
  have hNm : N - 1 ≠ 0 := by omega
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : positivePower N =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [positivePower, max_eq_right hy.le, show N ≠ 0 by omega]
    simpa [positivePower, max_eq_right hx.le, hNm] using
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hp : HasDerivWithinAt (positivePower N) 0 (Ici 0) 0 := by
      have hd0 := by
        simpa [Pi.pow_apply, id_eq, zero_pow hNm, mul_zero, zero_mul] using
          ((hasDerivAt_id (0 : ℝ)).fun_pow N).hasDerivWithinAt (s := Ici 0)
      exact hd0.congr (fun y hy => by simp [positivePower, max_eq_left hy])
        (by simp [positivePower])
    have hn : HasDerivWithinAt (positivePower N) 0 (Iic 0) 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun y hy => by simp [positivePower, max_eq_right hy, show N ≠ 0 by omega])
        (by simp [positivePower, show N ≠ 0 by omega])
    have hu := hp.union hn
    rw [Ici_union_Iic] at hu
    simpa [positivePower, hNm] using hasDerivWithinAt_univ.mp hu
  · have heq : positivePower N =ᶠ[𝓝 x] fun y => y ^ N := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [positivePower, max_eq_left hy.le]
    simpa [positivePower, max_eq_left hx.le] using
      ((hasDerivAt_id x).pow N).congr_of_eventuallyEq heq

private theorem positivePower_deriv :
    deriv (positivePower N) = fun x => N * positivePower (N - 1) x := by
  funext x
  exact (positivePower_derivative hN x).deriv

end

private theorem positivePower_contDiff_two {N} (hN : 3 ≤ N) :
    ContDiff ℝ 2 (positivePower N) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (positivePower_derivative (by omega) x).differentiableAt, ?_, ?_⟩
  · norm_num
  · rw [positivePower_deriv (by omega)]
    exact contDiff_const.mul (by
        have hN : 2 ≤ N - 1 := by omega
        rw [contDiff_one_iff_deriv, positivePower_deriv hN]
        exact ⟨fun x => (positivePower_derivative hN x).differentiableAt,
          continuous_const.mul ((continuous_id.max continuous_const).pow (N - 1 - 1))⟩)

/-- A source-admissible integer gives a strictly positive barrier constant. -/
theorem exists_retention_barrier_order (d : ℕ) (hd : 1 ≤ d)
    lam Lam (hlam : 0 < lam) (hlamLam : lam ≤ Lam) :
    ∃ N, 3 ≤ N ∧ 2 * (N - 1 : ℕ) * lam > (d : ℝ) * Lam ∧
      0 < barrierC d N lam Lam := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 3 (d * Lam / (2 * lam)))
  have hineq :=
    (div_lt_iff₀ (by positivity)).mp ((le_max_right _ _).trans_lt hn)
  refine ⟨n + 1, ?_, ?_, ?_⟩
  · have : 3 < n := by exact_mod_cast (le_max_left _ _).trans_lt hn
    omega
  · exact (by nlinarith :
      2 * (n : ℝ) * lam > d * Lam)
  · unfold barrierC
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hpos : 0 < (n : ℝ) + 1 := by positivity
    nlinarith [mul_pos hpos (show 0 < 2 * (n : ℝ) * lam - d * Lam by linarith)]

/-- The positive-part polynomial barrier is globally twice continuously differentiable. -/
theorem retention_barrier_contDiff {d N} (hN : 3 ≤ N) s :
    ContDiff ℝ 2 (barrier (d := d) N s) := (positivePower_contDiff_two hN).comp
    (contDiff_const.sub (PDE.contDiff_vecNormSq.of_le (by norm_num) |>.div_const _))

private def radialProfile (N : ℕ) (s r : ℝ) : ℝ := positivePower N (1 - r / s ^ 2)

section
variable {N : ℕ}

section
variable (hN : 2 ≤ N)
include hN

private theorem radialProfile_derivative s r :
    HasDerivAt (radialProfile N s)
      (-(N / s ^ 2) * positivePower (N - 1) (1 - r / s ^ 2)) r :=
        ((positivePower_derivative hN (1 - r / s ^ 2)).comp r
          (((hasDerivAt_id r).div_const (s ^ 2)).const_sub 1)).congr_deriv (by ring)

private theorem radialProfile_deriv s :
    deriv (radialProfile N s) =
      fun r => -(N / s ^ 2) * positivePower (N - 1) (1 - r / s ^ 2) := by
  funext r
  exact (radialProfile_derivative hN s r).deriv

end

section
variable (hN : 3 ≤ N)
include hN

private theorem radialProfile_second_deriv s r :
    deriv (deriv (radialProfile N s)) r =
      (N / s ^ 2) * ((N - 1 : ℕ) / s ^ 2) *
        positivePower (N - 2) (1 - r / s ^ 2) := by
  rw [radialProfile_deriv (by omega)]
  have h := (radialProfile_derivative (N := N - 1) (by omega) s r).const_mul
    (-(N / s ^ 2))
  have heq : (fun r => -(N / s ^ 2) *
      positivePower (N - 1) (1 - r / s ^ 2)) =
      (-(N / s ^ 2) * radialProfile (N - 1) s ·) := rfl
  rw [heq, h.deriv]
  rw [show N - 1 - 1 = N - 2 by omega]
  ring

private theorem radialProfile_contDiff s :
    ContDiff ℝ 2 (radialProfile N s) :=
  (positivePower_contDiff_two hN).comp
    (contDiff_const.sub (contDiff_id.div_const _))

end

end

section
variable {d N : ℕ} (hN : 3 ≤ N)
include hN

/-- The global gradient formula uses the literal positive part, including the boundary. -/
theorem retention_barrier_gradient s (Y : PDE.Vec d) :
    PDE.classicalGradient (barrier N s) Y =
      (-2 * N / s ^ 2 * (max (1 - PDE.vecNormSq Y / s ^ 2) 0) ^ (N - 1)) • Y := by
  have h := classicalGradient_comp_vecNormSq_sub
    (radialProfile_derivative (by omega : 2 ≤ N) s
      (PDE.vecNormSq (Y - 0))).differentiableAt
  simp only [sub_zero] at h
  change PDE.classicalGradient (fun y => radialProfile N s (PDE.vecNormSq y)) Y = _
  rw [h, radialProfile_deriv (by omega)]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, positivePower]
  ring

/-- The global Hessian formula uses the literal positive part through order two. -/
theorem retention_barrier_hessian
    s (hs : 0 < s) Y :
    Hess (barrier N s) Y =
      (-2 * N / s ^ 2 * (max (1 - PDE.vecNormSq Y / s ^ 2) 0) ^ (N - 1)) • 1 +
      ((4 * N * (N - 1 : ℕ) / s ^ 4 *
        (max (1 - PDE.vecNormSq Y / s ^ 2) 0) ^ (N - 2)) •
          Matrix.of (fun i j => Y i * Y j) : PDE.Mat d) := by
  have hs0 := hs.ne'
  ext i j
  change sliceHessian (fun y => radialProfile N s (PDE.vecNormSq y)) Y i j = _
  have h := sliceHessian_comp_vecNormSq_sub
    (m := (0 : PDE.Vec d)) (x := Y)
    (radialProfile_contDiff hN s).contDiffAt i j
  simp only [sub_zero] at h
  rw [h, radialProfile_second_deriv hN, radialProfile_deriv (by omega)]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    positivePower, Pi.zero_apply, sub_zero, Matrix.of_apply]
  generalize max (1 - PDE.vecNormSq Y / s ^ 2) 0 = w
  split_ifs <;> field_simp [hs0] <;> ring

/-- The source retention polynomial, including its boundary jets. -/
theorem retention_polynomial_barrier
    s (hs : 0 < s) :
    ContDiff ℝ 2 (barrier (d := d) N s) ∧
    (∀ Y : PDE.Vec d, 0 ≤ barrier N s Y ∧ barrier N s Y ≤ 1) ∧ barrier (d := d) N s 0 = 1 ∧
    (∀ Y, Y ∈ PDE.euclideanBall 0 s →
      PDE.classicalGradient (barrier N s) Y =
        (-2 * N / s ^ 2 * (1 - PDE.vecNormSq Y / s ^ 2) ^ (N - 1)) • Y ∧
      Hess (barrier N s) Y =
        (-2 * N / s ^ 2 * (1 - PDE.vecNormSq Y / s ^ 2) ^ (N - 1)) • 1 +
        ((4 * N * (N - 1 : ℕ) / s ^ 4 *
          (1 - PDE.vecNormSq Y / s ^ 2) ^ (N - 2)) •
            Matrix.of (fun i j => Y i * Y j) : PDE.Mat d)) ∧
    (∀ Y : PDE.Vec d, Y ∉ PDE.euclideanBall 0 s →
      barrier N s Y = 0 ∧ PDE.classicalGradient (barrier N s) Y = 0 ∧
        Hess (barrier N s) Y = 0) := by
  have hs2 := sq_pos_of_pos hs
  have hpow1 : N - 1 ≠ 0 := by omega
  have hpow2 : N - 2 ≠ 0 := by omega
  refine ⟨retention_barrier_contDiff hN s, ?_, ?_, ?_, ?_⟩
  · intro Y
    have h0 : 0 ≤ max (1 - PDE.vecNormSq Y / s ^ 2) 0 := le_max_right _ _
    refine ⟨pow_nonneg h0 _, pow_le_one₀ h0 ?_⟩
    have hdiv := div_nonneg (PDE.vecNormSq_nonneg Y) hs2.le
    exact max_le (by linarith) zero_le_one
  · simp [barrier, PDE.vecNormSq, PDE.vecDot]
  · intro Y hY
    have hw : 0 ≤ 1 - PDE.vecNormSq Y / s ^ 2 := by
      have := (div_lt_one hs2).mpr (by
        simpa only [PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq, sub_zero] using hY)
      linarith
    rw [retention_barrier_gradient hN s Y, retention_barrier_hessian hN s hs Y,
      max_eq_left hw]
    exact ⟨rfl, rfl⟩
  · intro Y hY
    have hw : 1 - PDE.vecNormSq Y / s ^ 2 ≤ 0 := by
      have := (one_le_div hs2).mpr (by
        simpa only [PDE.euclideanBall, PDE.euclideanSqDist, mem_ofPred_eq,
          sub_zero, not_lt] using hY)
      linarith
    rw [retention_barrier_gradient hN s Y, retention_barrier_hessian hN s hs Y]
    simp [barrier, max_eq_right hw, show N ≠ 0 by omega, hpow1, hpow2]

end

open Matrix
open scoped MatrixOrder BigOperators

/-!
# Elliptic contraction bounds for the retention barrier

The standing positive ellipticity hypotheses are retained explicitly.
-/

private theorem young_of_square {X U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hX : X ^ 2 ≤ 4 * U * V) : X ≤ U + V := by
  nlinarith [sq_nonneg (U - V)]

/-- Young absorption gives the source global drift inequality. -/
theorem retention_barrier_drift_inequality {d N : ℕ} (hN : 3 ≤ N) (lam Lam s H : ℝ) (hs : 0 < s) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hc : 0 < barrierC d N lam Lam) A (hA : A.IsSymm)
    (hlo : lam • 1 ≤ A) (hhi : A ≤ Lam • (1 : PDE.Mat d))
    a Y (ha : PDE.vecEuclideanNorm a ≤ H) :
    -barrierRate d N lam Lam s H * barrier N s Y ≤
      matrixContraction A (Hess (barrier N s) Y) -
        PDE.vecDot a (PDE.classicalGradient (barrier N s) Y) := by
  by_cases hY : Y ∈ PDE.euclideanBall 0 s
  · have hsecond :
      -(2 * N * d * Lam / s ^ 2) * barrier N s Y +
      barrierC d N lam Lam / s ^ 4 *
        (1 - PDE.vecNormSq Y / s ^ 2) ^ (N - 2) * PDE.vecNormSq Y ≤
      matrixContraction A (Hess (barrier N s) Y) := by
      have hLam := (hlam.trans_le hlamLam).le
      have hs2 := sq_pos_of_pos hs
      have hR := PDE.vecNormSq_nonneg Y
      set w := 1 - PDE.vecNormSq Y / s ^ 2 with hw
      have hw0 : 0 ≤ w := by
        have := (div_lt_one hs2).mpr (by
          simpa only [PDE.euclideanBall, PDE.euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using hY)
        dsimp [w]; linarith
      have hw1 : w ≤ 1 := by
        have := div_nonneg hR hs2.le
        linarith
      have htrace := HypoellipticAleksandrov.Parabolic.trace_le_natCast_mul_of_loewner_upper hhi
      have hquad := vecDot_mulVec_lower_of_loewner hlo Y
      have hgradH := (retention_polynomial_barrier hN s hs).2.2.2.1 Y hY
      rw [hgradH.2, matrixContraction_add_right, matrixContraction_smul_right,
        matrixContraction_smul_right, HypoellipticAleksandrov.Parabolic.movingLens_matrixContraction_one_eq_trace, show matrixContraction A (Matrix.of (fun i j => Y i * Y j)) = PDE.vecDot Y (A *ᵥ Y) from by
            classical
            unfold matrixContraction PDE.vecDot Matrix.mulVec dotProduct
            simp [Matrix.of_apply]
            simp [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            ring]
      have hneg : -2 * (N : ℝ) / s ^ 2 * w ^ (N - 1) ≤ 0 := by
        have hnonneg : 0 ≤ 2 * (N : ℝ) / s ^ 2 * w ^ (N - 1) := by positivity
        convert neg_nonpos.mpr hnonneg using 1; ring
      have hpos : 0 ≤ 4 * (N : ℝ) * (N - 1 : ℕ) / s ^ 4 * w ^ (N - 2) := by
        positivity
      have ht := mul_le_mul_of_nonpos_left htrace hneg
      have hq := mul_le_mul_of_nonneg_left hquad hpos
      apply le_trans _ (add_le_add ht hq)
      have hpow1 : w ^ (N - 1) = w ^ (N - 2) * w := by
        rw [show N - 1 = N - 2 + 1 by omega, pow_succ]
      have hpow2 : w ^ N = w ^ (N - 2) * w ^ 2 := by
        calc
          w ^ N = w ^ (N - 2 + 2) := congrArg (w ^ ·) (by omega)
          _ = w ^ (N - 2) * w ^ 2 := pow_add _ _ _
      have hrem : 0 ≤ 2 * (N : ℝ) * d * Lam / s ^ 4 *
          w ^ (N - 2) * PDE.vecNormSq Y * (1 - w) := by
        positivity
      have hid : PDE.vecNormSq Y = s ^ 2 * (1 - w) := by
        dsimp [w]
        field_simp [hs.ne']
        ring
      calc
        _ = -2 * N / s ^ 2 * w ^ (N - 1) * (d * Lam) +
            4 * N * (N - 1 : ℕ) / s ^ 4 * w ^ (N - 2) * (lam * PDE.vecNormSq Y) -
            2 * (N : ℝ) * d * Lam / s ^ 4 * w ^ (N - 2) *
              PDE.vecNormSq Y * (1 - w) := by
          unfold barrier barrierC
          rw [max_eq_left hw0, hpow1, hpow2, hid]
          field_simp [hs.ne']
          ring
        _ ≤ _ := sub_le_self _ hrem
    have hyoung :
      PDE.vecDot a (PDE.classicalGradient (barrier N s) Y) ≤
      barrierC d N lam Lam / s ^ 4 *
        (1 - PDE.vecNormSq Y / s ^ 2) ^ (N - 2) * PDE.vecNormSq Y +
      N ^ 2 * H ^ 2 / barrierC d N lam Lam * barrier N s Y := by
      have hR := PDE.vecNormSq_nonneg Y
      set w := 1 - PDE.vecNormSq Y / s ^ 2 with hw
      have hw0 : 0 ≤ w := by
        have := (div_lt_one (sq_pos_of_pos hs)).mpr (by
          simpa only [PDE.euclideanBall, PDE.euclideanSqDist, Set.mem_ofPred_eq, sub_zero] using hY)
        linarith
      have hH := (PDE.vecEuclideanNorm_nonneg a).trans ha
      have hCS : PDE.vecDot a Y ^ 2 ≤ H ^ 2 * PDE.vecNormSq Y :=
        (PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq a Y).trans
          (mul_le_mul_of_nonneg_right (by
            have hn := PDE.vecEuclideanNorm_nonneg a
            have heq := PDE.vecEuclideanNorm_sq a
            nlinarith) hR)
      have hgrad := (retention_polynomial_barrier hN s hs).2.2.2.1 Y hY
      have hdot : PDE.vecDot a (PDE.classicalGradient (barrier N s) Y) =
          -2 * N / s ^ 2 * w ^ (N - 1) * PDE.vecDot a Y := by
        rw [hgrad.1]
        unfold PDE.vecDot
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      have hψ : barrier N s Y = w ^ N := by
        unfold barrier
        rw [max_eq_left hw0]
      have hpow : (w ^ (N - 1)) ^ 2 = w ^ (N - 2) * w ^ N := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hsq := mul_le_mul_of_nonneg_left hCS
        (sq_nonneg (-2 * (N : ℝ) / s ^ 2 * w ^ (N - 1)))
      have hid : (-2 * (N : ℝ) / s ^ 2 * w ^ (N - 1)) ^ 2 *
          (H ^ 2 * PDE.vecNormSq Y) =
          4 * (barrierC d N lam Lam / s ^ 4 * w ^ (N - 2) * PDE.vecNormSq Y) *
            ((N : ℝ) ^ 2 * H ^ 2 / barrierC d N lam Lam * w ^ N) := by
        rw [mul_pow, hpow]
        field_simp [hs.ne', hc.ne']
        ring
      rw [hdot, hψ]
      apply young_of_square (by positivity) (by positivity)
      rw [mul_pow, hid.symm]
      exact hsq
    unfold barrierRate
    linarith
  · obtain ⟨hψ, hgrad, hHess⟩ := (retention_polynomial_barrier hN s hs).2.2.2.2 Y hY
    rw [hψ, hgrad, hHess]
    simp [matrixContraction, PDE.vecDot]

open MeasureTheory
open HypoellipticAleksandrov.KineticAleksandrov.SectionTwo

/-!
# The coefficient-uniform retention rate bound

This elementary closing bound preserves the source's ellipticity signs and
literal radius dependence.
-/

end HypoellipticAleksandrov.KineticAleksandrov.Decay
