/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Pi

/-! # Identity from real boxes -/

@[expose] public section

open Filter Topology Set

namespace DOZZ.Proofs

theorem frequently_eq_of_real_interval (a R : ℝ) (hR : 0 < R) (f g : ℂ → ℂ)
    (heq : ∀ x : ℝ, |x - a| < R → f (x : ℂ) = g (x : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (a : ℂ), f z = g z := by
  rw [Filter.frequently_iff]; intro V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hV
  set δ := min ε R / 2
  have hδ : 0 < δ := half_pos (lt_min hε hR)
  refine ⟨((a + δ : ℝ) : ℂ), hball ⟨?_, ?_⟩, heq (a + δ) ?_⟩
  · simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      using (half_lt_self (lt_min hε hR)).trans_le (min_le_left _ _)
  · simp [hδ.ne']
  · simpa [abs_of_pos hδ] using (half_lt_self (lt_min hε hR)).trans_le (min_le_right _ _)

theorem eqOn_of_preconnected_of_eventuallyEq {N : ℕ} (U : Set (Fin N → ℂ))
    (hU : IsOpen U) (hconn : IsPreconnected U) (f g : (Fin N → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (a : Fin N → ℂ) (ha : a ∈ U) (heq : f =ᶠ[𝓝 a] g) : EqOn f g U := by
  let Z := {z | f =ᶠ[𝓝 z] g}
  have hclosed : closure Z ∩ U ⊆ Z := fun z ⟨hz1, hz2⟩ => by
    obtain ⟨R, hR, hRU⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hz2)
    obtain ⟨b, hbZ, hbd⟩ := Metric.mem_closure_iff.1 hz1 R hR
    have hb : b ∈ Metric.ball z R := by simpa [Metric.mem_ball, dist_comm] using hbd
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hR) fun w hw => ?_
    let aff : ℂ →ᵃ[ℝ] (Fin N → ℂ) :=
      ((ContinuousLinearMap.toSpanSingleton ℂ (w - b)).restrictScalars ℝ).toLinearMap.toAffineMap + AffineMap.const ℝ ℂ b
    have hL : Differentiable ℂ (aff : ℂ → Fin N → ℂ) := by
      rw [show (aff : ℂ → Fin N → ℂ) = fun t => b + t • (w - b) by funext t; simp [aff, add_comm]]
      exact (differentiable_const b).add (differentiable_id.smul_const (w - b))
    have hV : IsOpen (aff ⁻¹' Metric.ball z R) := Metric.isOpen_ball.preimage hL.continuous
    have hid := (((hf.mono hRU).comp hL.differentiableOn fun _ ht => ht).analyticOnNhd hV).eqOn_of_preconnected_of_eventuallyEq
      (((hg.mono hRU).comp hL.differentiableOn fun _ ht => ht).analyticOnNhd hV)
      ((convex_ball z R).affine_preimage aff).isPreconnected
      (show (0 : ℂ) ∈ aff ⁻¹' Metric.ball z R by simpa [aff] using hb)
      (hbZ.comp_tendsto (by simpa [aff] using hL.continuous.continuousAt.tendsto (x := (0 : ℂ))))
      (show (1 : ℂ) ∈ aff ⁻¹' Metric.ball z R by simpa [aff] using hw)
    simpa [aff] using hid
  intro z hz
  have hz' : f =ᶠ[𝓝 z] g := hconn.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨a, ha, heq⟩ hclosed hz
  exact hz'.eq_of_nhds

theorem eqOn_polydisc_of_real_box {N : ℕ} (a : Fin N → ℝ) (R : Fin N → ℝ)
    (hR : ∀ i, 0 < R i) (f g : (Fin N → ℂ) → ℂ)
    (hf : DifferentiableOn ℂ f (complexPolydisc (fun i => (a i : ℂ)) R))
    (hg : DifferentiableOn ℂ g (complexPolydisc (fun i => (a i : ℂ)) R))
    (heq : ∀ x : Fin N → ℝ, (∀ i, |x i - a i| < R i) →
      f (fun i => (x i : ℂ)) = g (fun i => (x i : ℂ))) :
    EqOn f g (complexPolydisc (fun i => (a i : ℂ)) R) := by
  classical
  intro z hz
  let mix (S : Finset (Fin N)) (x : Fin N → ℝ) : Fin N → ℂ := fun i => if i ∈ S then z i else (x i : ℂ)
  have hmix : ∀ S : Finset (Fin N), ∀ x : Fin N → ℝ, (∀ i, |x i - a i| < R i) → f (mix S x) = g (mix S x) := by
    intro S; induction S using Finset.induction_on with
    | empty => intro x hx; simpa [mix] using heq x hx
    | @insert i S hi ih =>
      intro x hx
      let y := mix S x
      have hy : y ∈ complexPolydisc (fun j => (a j : ℂ)) R := fun j => by
        by_cases hj : j ∈ S
        · simpa [y, mix, hj] using hz j
        · simpa [y, mix, hj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hx j
      have hmap : MapsTo (Function.update y i) (Metric.ball (a i : ℂ) (R i)) (complexPolydisc (fun j => (a j : ℂ)) R) :=
        fun w hw j => by
          by_cases hj : j = i
          · subst hj; simpa [Metric.mem_ball, dist_eq_norm] using hw
          · simpa [Function.update_of_ne hj] using hy j
      have hupd : DifferentiableOn ℂ (Function.update y i) (Metric.ball (a i : ℂ) (R i)) :=
        fun w _ => (hasFDerivAt_update y w).differentiableAt.differentiableWithinAt
      have hid := ((hf.comp hupd hmap).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_frequently_eq
        ((hg.comp hupd hmap).analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected
        (Metric.mem_ball_self (hR i))
        (frequently_eq_of_real_interval (a i) (R i) (hR i) _ _ fun w hw => by
          have hx' : ∀ j, |Function.update x i w j - a j| < R j := fun j => by
            by_cases hj : j = i <;> [subst hj; simp [Function.update_of_ne hj, hx j]]
            simpa using hw
          have he := ih (Function.update x i w) hx'
          have hmu : mix S (Function.update x i w) = Function.update y i (w : ℂ) := by
            funext j; by_cases hj : j = i <;> simp [y, mix, hi, hj]
          rwa [hmu] at he)
        (show z i ∈ Metric.ball (a i : ℂ) (R i) by simpa [Metric.mem_ball, dist_eq_norm] using hz i)
      rwa [show mix (insert i S) x = Function.update y i (z i) by funext j; by_cases hj : j = i <;> simp [y, mix, hj]]
  simpa [mix] using hmix Finset.univ a (by simpa using hR)

theorem exists_closed_polydisc_subset_open {N : ℕ} (U : Set (Fin N → ℂ))
    (hU : IsOpen U) (a : Fin N → ℂ) (ha : a ∈ U) :
    ∃ R : Fin N → ℝ, (∀ i, 0 < R i) ∧
      Set.pi Set.univ (fun i => Metric.closedBall (a i) (R i)) ⊆ U ∧
      complexPolydisc a R ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds ha)
  refine ⟨fun _ => ε / 2, fun _ => half_pos hε, fun z hz => hball ?_, fun z hz => hball ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; exact (show ‖z i - a i‖ ≤ ε / 2 by simpa [Metric.mem_closedBall, dist_eq_norm] using hz i (mem_univ i)).trans_lt (half_lt_self hε)
  · rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hε]
    intro i; exact (hz i).trans (half_lt_self hε)

end DOZZ.Proofs
