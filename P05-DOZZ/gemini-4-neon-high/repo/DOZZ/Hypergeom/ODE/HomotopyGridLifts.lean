/-
Copyright (c) 2026 Scott Armstrong and Amélie Loher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import DOZZ.Hypergeom.ODE.HomotopyGrid
public import DOZZ.Hypergeom.ODE.PathLift

/-! The finite homotopy grid supplies continuous Picard lifts on its lower and upper boundary
paths, with equal endpoint values. -/

@[expose] public section

open Set

namespace DOZZ.Proofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- One horizontal Picard transfer in a finite homotopy grid. -/
noncomputable def homotopyGridRight
    {Γ : ℝ × ℝ → ℂ} {U : Set ℂ} {H : ℂ → E →L[ℂ] E} {y : E}
    (G : HomotopyPicardGrid Γ U H y) (i j : ℕ) (v : E) : E :=
  if hi : i < G.N then
    if hj : j ≤ G.N then
      localPicardTransfer G.r G.M H (G.data i (Nat.le_of_lt hi) j hj) v (G.node (i + 1) j)
    else v
  else v

/-- Extend the row-disk definition to all natural indices; only indices at most `N` are used. -/
noncomputable def homotopyGridRowChain
    {Γ : ℝ × ℝ → ℂ} {U : Set ℂ} {H : ℂ → E →L[ℂ] E} {y : E}
    (G : HomotopyPicardGrid Γ U H y) (j : ℕ) (hj : j ≤ G.N)
    (i : ℕ) : HolomorphicDiskSolution H G.r :=
  holomorphicDiskSolutionOfBound (G.node (min i G.N) j) G.r G.M H
    (G.data (min i G.N) (Nat.min_le_right _ _) j hj).differentiable
    (finiteGridHorizontal (homotopyGridRight G) 0 j (min i G.N) y)
    G.M_nonneg (G.data (min i G.N) (Nat.min_le_right _ _) j hj).bounded

theorem homotopyGridRowChain_initial
    {Γ : ℝ × ℝ → ℂ} {U : Set ℂ} {H : ℂ → E →L[ℂ] E} {y : E}
    (G : HomotopyPicardGrid Γ U H y) (j : ℕ) (hj : j ≤ G.N)
    (i : ℕ) (hi : i ≤ G.N) :
    (homotopyGridRowChain G j hj i).initial =
      finiteGridHorizontal (homotopyGridRight G) 0 j i y := by
  simp [homotopyGridRowChain, Nat.min_eq_left hi, holomorphicDiskSolutionOfBound]

/-- A finite homotopy grid yields continuous local-solution lifts of both boundary paths, and
their terminal values agree. The local formulas are retained for later lift-uniqueness arguments. -/
theorem homotopy_grid_boundary_lifts_endpoint_eq_with_formulas
    {Γ : ℝ × ℝ → ℂ} {U : Set ℂ} {H : ℂ → E →L[ℂ] E} {y : E}
    (G : HomotopyPicardGrid Γ U H y)
    (hΓ : ContinuousOn Γ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ bottom top : ℝ → E,
      ContinuousOn bottom (Icc (0 : ℝ) 1) ∧
      ContinuousOn top (Icc (0 : ℝ) 1) ∧
      bottom 0 = y ∧ top 0 = y ∧ bottom 1 = top 1 ∧
      (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ))
        (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        bottom t = (homotopyGridRowChain G 0 (by omega) i).solution (Γ (t, 0))) ∧
      (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ))
        (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        top t = (homotopyGridRowChain G G.N le_rfl i).solution (Γ (t, 1))) ∧
      (∀ i ≤ G.N, (homotopyGridRowChain G 0 (by omega) i).center =
        Γ ((i : ℝ) / (G.N : ℝ), 0)) ∧
      (∀ i ≤ G.N, ∀ z ∈ Metric.ball
        (homotopyGridRowChain G 0 (by omega) i).center G.r, ‖H z‖ ≤ G.M) ∧
      (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ))
        (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        Γ (t, 0) ∈ Metric.ball (homotopyGridRowChain G 0 (by omega) i).center (G.r / 2)) ∧
      (∀ i < G.N, ∀ z ∈ Metric.ball
        (homotopyGridRowChain G 0 (by omega) (i + 1)).center (G.r / 2),
        (homotopyGridRowChain G 0 (by omega) i).solution z =
          (homotopyGridRowChain G 0 (by omega) (i + 1)).solution z) ∧
      (∀ i ≤ G.N, (homotopyGridRowChain G G.N le_rfl i).center =
        Γ ((i : ℝ) / (G.N : ℝ), 1)) ∧
      (∀ i ≤ G.N, ∀ z ∈ Metric.ball
        (homotopyGridRowChain G G.N le_rfl i).center G.r, ‖H z‖ ≤ G.M) ∧
      (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ))
        (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        Γ (t, 1) ∈ Metric.ball (homotopyGridRowChain G G.N le_rfl i).center (G.r / 2)) ∧
      (∀ i < G.N, ∀ z ∈ Metric.ball
        (homotopyGridRowChain G G.N le_rfl (i + 1)).center (G.r / 2),
        (homotopyGridRowChain G G.N le_rfl i).solution z =
          (homotopyGridRowChain G G.N le_rfl (i + 1)).solution z) := by
  have hNreal : 0 < (G.N : ℝ) := by exact_mod_cast G.N_pos
  have hGNN : (G.N : ℝ) / (G.N : ℝ) = 1 := div_self hNreal.ne'
  -- Unified builder for any horizontal row `j` at vertical coordinate `s = j / G.N ∈ [0, 1]`
  have hrow : ∀ (j : ℕ) (hj : j ≤ G.N) (s : ℝ), s ∈ Icc (0 : ℝ) 1 → (j : ℝ) / (G.N : ℝ) = s →
      (∀ i < G.N, dist (G.node (i + 1) j) (G.node i j) < G.r / 2) →
      (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ)) (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        dist (Γ (t, s)) (Γ ((i : ℝ) / (G.N : ℝ), s)) < G.r / 2) →
      ∃ f : ℝ → E,
        ContinuousOn f (Icc (0 : ℝ) 1) ∧ f 0 = y ∧
        f 1 = finiteGridHorizontal (homotopyGridRight G) 0 j G.N y ∧
        (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ)) (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
          f t = (homotopyGridRowChain G j hj i).solution (Γ (t, s))) ∧
        (∀ i ≤ G.N, (homotopyGridRowChain G j hj i).center = Γ ((i : ℝ) / (G.N : ℝ), s)) ∧
        (∀ i ≤ G.N, ∀ z ∈ Metric.ball (homotopyGridRowChain G j hj i).center G.r, ‖H z‖ ≤ G.M) ∧
        (∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ)) (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
          Γ (t, s) ∈ Metric.ball (homotopyGridRowChain G j hj i).center (G.r / 2)) ∧
        (∀ i < G.N, ∀ z ∈ Metric.ball (homotopyGridRowChain G j hj (i + 1)).center (G.r / 2),
          (homotopyGridRowChain G j hj i).solution z =
            (homotopyGridRowChain G j hj (i + 1)).solution z) := by
    intro j hj s hs hjs hdist hcov
    let D := homotopyGridRowChain G j hj
    have hcenterNode (i : ℕ) (hi : i ≤ G.N) : (D i).center = G.node i j := by
      simp [D, homotopyGridRowChain, Nat.min_eq_left hi, holomorphicDiskSolutionOfBound]
    have hcenter (i : ℕ) (hi : i ≤ G.N) : (D i).center = Γ ((i : ℝ) / (G.N : ℝ), s) := by
      rw [hcenterNode i hi, G.node_eq i hi j hj, hjs]
    have hbound (i : ℕ) (hi : i ≤ G.N) (z : ℂ) (hz : z ∈ Metric.ball (D i).center G.r) :
        ‖H z‖ ≤ G.M := (G.data i hi j hj).bounded z (by rwa [hcenterNode i hi] at hz)
    have hcover : ∀ i < G.N, ∀ t ∈ Icc ((i : ℝ) / (G.N : ℝ)) (((i + 1 : ℕ) : ℝ) / (G.N : ℝ)),
        Γ (t, s) ∈ Metric.ball (D i).center (G.r / 2) := fun i hi t ht => by
      rw [Metric.mem_ball, hcenter i hi.le]; exact hcov i hi t ht
    have hoverlap : ∀ i < G.N, ∀ z ∈ Metric.ball (D (i + 1)).center (G.r / 2),
        (D i).solution z = (D (i + 1)).solution z := fun i hi z hz => by
      have hi1 : i + 1 ≤ G.N := hi
      have hstart : (D i).solution (D (i + 1)).center = (D (i + 1)).solution (D (i + 1)).center := by
        rw [(D (i + 1)).solution_center, hcenterNode (i + 1) hi1]
        simp [D, homotopyGridRowChain, Nat.min_eq_left hi.le,
          holomorphicDiskSolutionOfBound, finiteGridHorizontal, homotopyGridRight, localPicardTransfer, hi, hj]
      have hsub : Metric.ball (D (i + 1)).center (G.r / 2) ⊆ Metric.ball (D i).center G.r := fun w hw => by
        rw [Metric.mem_ball, hcenterNode i hi.le]
        rw [Metric.mem_ball, hcenterNode (i + 1) hi1] at hw
        calc dist w (G.node i j) ≤ dist w (G.node (i + 1) j) + dist (G.node (i + 1) j) (G.node i j) :=
              dist_triangle _ _ _
          _ < G.r / 2 + G.r / 2 := add_lt_add hw (hdist i hi)
          _ = G.r := by ring
      exact holomorphic_linear_system_solution_unique_of_eq_at (D (i + 1)).center (G.r / 2) G.M H
        G.M_nonneg (fun w hw => hbound (i + 1) hi1 w (Metric.ball_subset_ball (by linarith [G.r_pos]) hw))
        (fun w hw => (D i).derivative w (hsub hw))
        (fun w hw => (D (i + 1)).derivative w (Metric.ball_subset_ball (by linarith [G.r_pos]) hw))
        (Metric.mem_ball_self (half_pos G.r_pos)) hz hstart
    have hcont : ContinuousOn (fun t => Γ (t, s)) (Icc (0 : ℝ) 1) :=
      hΓ.comp (by fun_prop) fun t ht => ⟨ht, hs⟩
    obtain ⟨f, hfc, hf0, hf1, hff⟩ := exists_continuous_lift_from_disk_chain H hcont G.N G.N_pos G.r G.r_pos D y
      (by simpa using hcenter 0 (Nat.zero_le _))
      (by simpa [D, finiteGridHorizontal] using homotopyGridRowChain_initial G j hj 0 (Nat.zero_le _))
      hcenter hcover hoverlap
    refine ⟨f, hfc, hf0, ?_, hff, hcenter, hbound, hcover, hoverlap⟩
    rw [hf1, show Γ (1, s) = (D G.N).center by simpa [hGNN] using (hcenter G.N le_rfl).symm,
      (D G.N).solution_center]
    exact homotopyGridRowChain_initial G j hj G.N le_rfl
  obtain ⟨bottom, hbCont, hb0, hb1, hbForm, hbCent, hbBnd, hbCov, hbOv⟩ := hrow 0 (Nat.zero_le _) 0
    ⟨le_rfl, zero_le_one⟩ (by simp)
    (fun i hi => lt_trans (G.cells i hi 0 G.N_pos).1 (by linarith [G.r_pos]))
    (fun i hi t ht => lt_trans (by
      have hz : (0 : ℝ) ∈ Icc (((0 : ℕ) : ℝ) / (G.N : ℝ)) (((0 + 1 : ℕ) : ℝ) / (G.N : ℝ)) :=
        ⟨by norm_num, by positivity⟩
      simpa using G.cell_image i hi 0 G.N_pos t ht 0 hz) (by linarith [G.r_pos]))
  have hN := G.N_pos
  have hlast : G.N - 1 < G.N := by omega
  have hsucc : G.N - 1 + 1 = G.N := by omega
  obtain ⟨top, htCont, ht0, ht1, htForm, htCent, htBnd, htCov, htOv⟩ := hrow G.N le_rfl 1
    ⟨zero_le_one, le_rfl⟩ hGNN
    (fun i hi => by
      have h1 : dist (G.node (i + 1) G.N) (G.node i (G.N - 1)) < G.r / 4 := by
        simpa [hsucc] using (G.cells i hi (G.N - 1) hlast).2.2
      have h2 : dist (G.node i (G.N - 1)) (G.node i G.N) < G.r / 4 := by
        simpa [hsucc, dist_comm] using (G.cells i hi (G.N - 1) hlast).2.1
      linarith [dist_triangle (G.node (i + 1) G.N) (G.node i (G.N - 1)) (G.node i G.N)])
    (fun i hi t ht => by
      have h1 := G.cell_image i hi (G.N - 1) hlast t ht 1
        ⟨(div_le_one hNreal).2 (by exact_mod_cast Nat.sub_le G.N 1), by rw [hsucc, hGNN]⟩
      have h2 : dist (Γ ((i : ℝ) / (G.N : ℝ), ((G.N - 1 : ℕ) : ℝ) / (G.N : ℝ)))
          (Γ ((i : ℝ) / (G.N : ℝ), 1)) < G.r / 4 := by
        simpa [G.node_eq i hi.le G.N le_rfl, G.node_eq i hi.le (G.N - 1) (by omega),
          hGNN, hsucc, dist_comm] using (G.cells i hi (G.N - 1) hlast).2.1
      linarith [dist_triangle (Γ (t, 1)) (Γ ((i : ℝ) / (G.N : ℝ), ((G.N - 1 : ℕ) : ℝ) / (G.N : ℝ)))
        (Γ ((i : ℝ) / (G.N : ℝ), 1))])
  refine ⟨bottom, top, hbCont, htCont, hb0, ht0, hb1.trans (G.transfer_eq.trans ht1.symm),
    hbForm, htForm, hbCent, hbBnd, hbCov, hbOv, htCent, htBnd, htCov, htOv⟩

end DOZZ.Proofs
