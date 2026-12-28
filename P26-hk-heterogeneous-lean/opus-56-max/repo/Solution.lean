import HK

/-!
# Solution

The statements of `Challenge.lean`, written with the notations below, and their proofs. The definitions,
the generic theory and the tactic `tt` come from `HK.lean`.
-/

namespace HK

set_option maxHeartbeats 0

variable (t : ℕ) {ρ : ℝ}

/-! ### Notations -/

-- The trajectories: `x` for SBC, `y` and `z` for SBI, indexed by the number of agents.
notation "x₇" => traj Model.sbc sbc7_r sbc7_x0
notation "y₇" => traj Model.sbi sbi7_r sbi7_x0
notation "x₆" => traj Model.sbc sbc6_r sbc6_x0
notation "z₇" => traj Model.sbi sbi7b_r sbi7b_x0
notation "x₅" => traj Model.sbc sbc5_r sbc5_x0
notation "y₆" => traj Model.sbi sbi6_r sbi6_x0

/-- The decaying factor of the SBC systems of rate `−1/6`. -/
local notation "κ" => (-1 / 6) ^ t
/-- The decaying factor of the SBI systems of rate `sbiRate`. -/
local notation "μ" => sbiRate ^ t
/-- The vector `L + c v`: the limit `L` displaced in the direction `v` by the factor `c`. -/
notation "Mode" L:max v:max c => fun i => L i + c * v i
/-- `a…b` is the explicit set `{a, a + 1, …, b}` of consecutive agents. -/
macro a:num "…" b:num : term =>
  `(({$[$((List.Ico a.getNat b.getNat.succ).toArray.map Lean.quote):term],*} : Finset _))
/-- The table of the five-agent SBC systems. -/
notation "T₅" => ![{0}, 0…2, 1…3, 2…4, {4}]
/-- The table of the seven-agent SBI systems, with the neighbourhood of the middle agent. -/
notation "T₇" s => ![{0}, 0…3, 1…4, s, 2…5, 3…6, {6}]
/-- The cubic whose root cancels the real mode of the five-agent SBI system. -/
notation "cubic" x:max => 60 * x ^ 3 - 47 * x ^ 2 + 9 * x - 1

/-! ### Closed forms and tables of the explicit systems -/

theorem sbc7_closed_form : x₇ t = Mode sbc7_lim sbc7_v κ := by tt

theorem sbi7_closed_form : y₇ t = Mode sbi7_lim sbi_v μ / 2 := by tt

theorem sbc6_closed_form : x₆ t = Mode sbc6_lim sbc6_v κ := by tt

theorem sbi7b_closed_form : z₇ t = Mode sbi7b_lim sbi_v μ := by tt

theorem sbc5_closed_form : x₅ t = Mode sbc5_lim sbc5_v sbc5Rate ^ t := by tt

theorem sbi6_closed_form : y₆ t = Mode sbi6_lim sbi6_v sbi6Rate ^ t := by tt

theorem sbc9_closed_form : traj .sbc sbc9_r sbc9_x0 t =
    ![0, 20 + 2 * κ, 40 - 3 * κ, 100 + 3 * κ,
      120 - 2 * κ, 140, 210 + 12 / 11 * (κ - (1 / 5) ^ t), 280, 300] := by tt

theorem sbi8_closed_form : traj .sbi sbi8_r sbi8_x0 t =
    ![0, 60 + Real.goldenRatio⁻¹ * ((1 / 4) ^ t - μ), 70 + μ,
      100 - Real.goldenRatio * μ, 110, 120 + Real.goldenRatio * μ,
      150 - μ, 220] := by tt

-- From here on `tt` replaces a trajectory by its closed form.
attribute [simp ↓] sbc7_closed_form sbi7_closed_form sbc6_closed_form sbi7b_closed_form
  sbc5_closed_form sbi6_closed_form sbc9_closed_form sbi8_closed_form Function.iterate_succ_apply'

theorem sbc7_neighbors : neighbors .sbc sbc7_r (x₇ t) =
    ![{0}, 0…2, 1…4, if Even t then {3} else 2…4, 2…5, 4…6, {6}] := by tt

theorem sbi7_neighbors : neighbors .sbi sbi7_r (y₇ t) =
    T₇ if Even t then 1…5 else 2…4 := by tt

theorem sbc6_neighbors : neighbors .sbc sbc6_r (x₆ t) =
    ![{0}, 0…2, 0…3, 2…5, 3…5, {5}] := by tt

theorem sbi7b_neighbors : neighbors .sbi sbi7b_r (z₇ t) =
    T₇ 2…4 := by tt

theorem sbc5_neighbors : neighbors .sbc sbc5_r (x₅ t) =
    T₅ := by tt

theorem sbi6_neighbors : neighbors .sbi sbi6_r (y₆ t) =
    ![{0}, 0…3, 0…4, {0, 2, 3, 4, 5}, 2…5, {5}] := by tt

-- For each system: the limit, `fvct`, the per-step factor, no fixed state and no pseudo-stability.
def sbc7 := sys (-1 / 6) sbc7_closed_form sbc7_lim
def sbi7 := sys sbiRate sbi7_closed_form sbi7_lim
def sbc6 := sys (-1 / 6) sbc6_closed_form sbc6_lim
def sbi7b := sys sbiRate sbi7b_closed_form sbi7b_lim
def sbc5 := sys sbc5Rate sbc5_closed_form sbc5_lim
def sbi6 := sys sbi6Rate sbi6_closed_form sbi6_lim

/-! ### The four systems of Hegarty–Ognissanti–Wedin; Conjecture 2.2 -/

theorem tendsto_limits : x₇ ⟿ sbc7_lim ∧ y₇ ⟿ sbi7_lim ∧ x₆ ⟿ sbc6_lim ∧ z₇ ⟿ sbi7b_lim :=
  ⟨sbc7.1, sbi7.1, sbc6.1, sbi7b.1⟩

attribute [simp ↓] sbc7_neighbors sbi7_neighbors

theorem sbc7_digraph_not_eventually_constant : ∃ s, t ≤ s ∧
    proximityDigraph .sbc sbc7_r (x₇ s) ≠ proximityDigraph .sbc sbc7_r (x₇ t) := by
  use t + 1
  tt

theorem sbi7_digraph_not_eventually_constant : ∃ s, t ≤ s ∧
    proximityDigraph .sbi sbi7_r (y₇ s) ≠ proximityDigraph .sbi sbi7_r (y₇ t) := by
  use t + 1
  tt

theorem sbc6_digraph_constant : Same .sbc sbc6_r sbc6_x0 t sbc6_x0 := dc sbc6_neighbors

theorem sbi7b_digraph_constant : Same .sbi sbi7b_r sbi7b_x0 t sbi7b_x0 := dc sbi7b_neighbors

theorem not_fixedFrom : ¬FixedFrom x₇ t ∧ ¬FixedFrom y₇ t ∧ ¬FixedFrom x₆ t ∧ ¬FixedFrom z₇ t :=
  ⟨sbc7.2.2.2.1, sbi7.2.2.2.1, sbc6.2.2.2.1, sbi7b.2.2.2.1⟩

theorem not_pseudoStableAfter xinf yinf t :
    ¬PseudoStableAfter x₇ xinf t ∧ ¬PseudoStableAfter y₇ xinf t ∧
    ¬PseudoStableAfter x₆ yinf t ∧ ¬PseudoStableAfter z₇ xinf t :=
  ⟨sbc7.2.2.2.2, sbi7.2.2.2.2, sbc6.2.2.2.2, sbi7b.2.2.2.2⟩

theorem not_conjecture22_sbc_seven : ¬Conjecture22ForAgents .sbc 7 := by
  refine mt (· sbc7_r sbc7_x0 ?_) ?_
  tt
  simpa using sbc7_digraph_not_eventually_constant

theorem not_conjecture22_sbi_seven : ¬Conjecture22ForAgents .sbi 7 := by
  refine mt (· sbi7_r sbi7_x0 ?_) ?_
  tt
  simpa using sbi7_digraph_not_eventually_constant

theorem not_conjecture22_sbc : ¬Conjecture22For .sbc := mt (· 7) not_conjecture22_sbc_seven

theorem not_conjecture22_sbi : ¬Conjecture22For .sbi := mt (· 7) not_conjecture22_sbi_seven

theorem not_conjecture22 : ¬Conjecture22 := mt (· .sbc) not_conjecture22_sbc

/-! ### The two smaller systems; Conjecture 2.3 and Theorem 6.4(iv) -/

theorem small_tendsto : x₅ ⟿ sbc5_lim ∧ y₆ ⟿ sbi6_lim := ⟨sbc5.1, sbi6.1⟩

theorem small_digraph_constant :
    (Same .sbc sbc5_r sbc5_x0 t sbc5_x0) ∧ Same .sbi sbi6_r sbi6_x0 t sbi6_x0 :=
  ⟨dc sbc5_neighbors, dc sbi6_neighbors⟩

theorem small_not_fixedFrom : ¬FixedFrom x₅ t ∧ ¬FixedFrom y₆ t := ⟨sbc5.2.2.2.1, sbi6.2.2.2.1⟩

theorem small_not_pseudoStableAfter zinf yinf t :
    ¬PseudoStableAfter x₅ zinf t ∧ ¬PseudoStableAfter y₆ yinf t :=
  ⟨sbc5.2.2.2.2, sbi6.2.2.2.2⟩

-- The refutations given by the five-agent SBC and the six-agent SBI system.
def R5 := refute sbc5_neighbors sbc5.2.2.2
def R6 := refute sbi6_neighbors sbi6.2.2.2

theorem not_conjecture23_sbc_five : ¬Conjecture23ForAgents .sbc 5 := R5.1

theorem not_conjecture23_sbi_six : ¬Conjecture23ForAgents .sbi 6 := R6.1

theorem not_theorem64iv_sbc_five : ¬Theorem64ivForAgents .sbc 5 := R5.2.1

theorem not_theorem64iv_sbi_six : ¬Theorem64ivForAgents .sbi 6 := R6.2.1

theorem not_conjecture23_sbc : ¬Conjecture23For .sbc := mt (· 5) R5.1

theorem not_conjecture23_sbi : ¬Conjecture23For .sbi := mt (· 6) R6.1

theorem not_conjecture23 : ¬Conjecture23 := mt (· .sbc) not_conjecture23_sbc

theorem not_theorem64iv_sbc : ¬Theorem64ivFor .sbc := mt (· 5) R5.2.1

theorem not_theorem64iv_sbi : ¬Theorem64ivFor .sbi := mt (· 6) R6.2.1

theorem not_theorem64iv : ¬Theorem64iv := mt (· .sbc) not_theorem64iv_sbc

theorem not_theorem64iv_literal_sbc : ¬Theorem64ivLiteralFor .sbc := mt (· 5) R5.2.2

theorem not_theorem64iv_literal_sbi : ¬Theorem64ivLiteralFor .sbi := mt (· 6) R6.2.2

theorem not_theorem64iv_literal : ¬Theorem64ivLiteral := mt (· .sbc) not_theorem64iv_literal_sbc

theorem sbc5_fvct : fvct .sbc sbc5_r (x₅ t) = sbc5_lim := sbc5.2.1

theorem sbi6_fvct : fvct .sbi sbi6_r (y₆ t) = sbi6_lim := sbi6.2.1

/-! ### The spectator systems -/

theorem sbc9_neighbors : neighbors .sbc sbc9_r (traj .sbc sbc9_r sbc9_x0 t) =
    ![{0}, 0…2, 0…3, 2…5, 3…5, {5}, 4…8, {7}, {8}] := by tt

theorem sbc9_spectator_lt (ht : 1 ≤ t) : traj .sbc sbc9_r sbc9_x0 t 6 < 210 := by
  simp [mul_neg_iff, -one_div]
  left
  apply lt_of_abs_lt
  rw [abs_pow]
  gcongr
  grind

theorem sbi8_neighbors : neighbors .sbi sbi8_r (traj .sbi sbi8_r sbi8_x0 t) =
    ![{0}, {0, 1, 2, 4}, {0, 2, 3, 4}, 2…5, 3…5, 3…6, 4…7, {7}] := by tt

theorem sbi8_spectator_gt (ht : 1 ≤ t) : 60 < traj .sbi sbi8_r sbi8_x0 t 1 := by
  simp [mul_pos_iff, -one_div]
  left
  constructor
  positivity
  apply lt_of_abs_lt
  rw [abs_pow]
  gcongr
  tt

/-! ### Final values and per-step factors -/

theorem alternating_fvct : fvct .sbc sbc7_r (x₇ t) = sbc7_lim ∧ fvct .sbi sbi7_r (y₇ t) = sbi7_lim :=
  ⟨sbc7.2.1, sbi7.2.1⟩

theorem sbc6_fvct : fvct .sbc sbc6_r (x₆ t) = sbc6_lim := sbc6.2.1

section
variable (i : Fin 6) (hi : i ∈ 1…4)
include hi

theorem sbi6_perStepFactor :
    perStepFactor .sbi sbi6_r y₆ i t = sbi6Rate := sbi6.2.2.1

theorem sbc6_perStepFactor :
    perStepFactor .sbc sbc6_r x₆ i t = -1 / 6 := sbc6.2.2.1

theorem sbc6_perStepFactor_not_tendsto ρ (hρ : 0 ≤ ρ) :
    ¬(fun t => perStepFactor .sbc sbc6_r x₆ i t) ⟿ ρ := by
  simp only [sbc6_perStepFactor, hi]
  tt
end

theorem sbi7b_fvct : fvct .sbi sbi7b_r (z₇ t) = sbi7b_lim := sbi7b.2.1

section
variable (i : Fin 7) (hi : i ∈ ({1, 2, 4, 5} : Finset _))
include hi

theorem sbi7b_perStepFactor :
    perStepFactor .sbi sbi7b_r z₇ i t = sbiRate := sbi7b.2.2.1

theorem sbi7b_perStepFactor_not_tendsto ρ (hρ : 0 ≤ ρ) :
    ¬(fun t => perStepFactor .sbi sbi7b_r z₇ i t) ⟿ ρ := by
  simp only [sbi7b_perStepFactor, hi]
  tt
end

/-! ### Equi-topology distances of the limits -/

theorem equiTopologyDistance_pos :
    AllPos (equiTopologyDistance sbc6_r sbc6_lim) ∧
    AllPos (equiTopologyDistance sbi7b_r sbi7b_lim) := by
  constructor
  all_goals
    intro i
    apply mul_pos one_half_pos
    apply one_pos.trans_le
    refine le_csInf ⟨_, i + 1, by simp, .inl rfl⟩ ?_
    revert i
    tt

theorem equiTopologyDistance_eq_zero :
    (∀ i ∈ 2…4, equiTopologyDistance sbc7_r sbc7_lim i = 0) ∧
    ∀ i ∈ ({1, 3, 5} : Finset _), equiTopologyDistance sbi7_r sbi7_lim i = 0 := by
  constructor
  all_goals
    intro i hi
    apply mul_eq_zero_of_right
    apply IsLeast.csInf_eq
    constructor
    revert i
    tt
    grind [mem_lowerBounds]

/-! ### Five SBI agents with complex modes -/

theorem sbi5_root_exists : ∃ ρ : ℝ, 57 / 100 < ρ ∧ ρ < 29 / 50 ∧
    cubic ρ = 0 := by
  simp_rw [← and_assoc]
  apply intermediate_value_Ioo <;> norm_num
  fun_prop

section
variable (hlo : 57 / 100 < ρ) (hhi : ρ < 29 / 50) (hp : cubic ρ = 0)
  (t : ℕ) (i : Fin 5) (hi : i ∈ 1…3)
local notation "y₅" => traj Model.sbi sbi5_r (sbi5_x0 ρ)
/-- The offset of agent `i` at time `k`. -/
local notation "Δ" k:max => y₅ k i - sbi5_lim i

include hi in
theorem sbc5_perStepFactor : perStepFactor .sbc sbc5_r x₅ i t = sbc5Rate := sbc5.2.2.1

include hlo hhi

/-- The offsets contract by `2/3` in each step. -/
theorem off_bound : ∀ i, |sbi5Offset ρ t i| ≤ (2 / 3) ^ t / 3 := by
  induction t <;> tt

theorem sbi5_trajectory : y₅ t = sbi5_lim + sbi5Lift (sbi5Offset ρ t) := by
  have := off_bound hlo hhi
  tt

theorem sbi5_neighbors : neighbors .sbi sbi5_r (y₅ t) =
    ![{0}, {0, 1, 3}, 0…4, {0, 2, 3, 4}, {4}] := by
  have := off_bound hlo hhi
  rw [sbi5_trajectory hlo hhi]
  tt

theorem sbi5_tendsto : y₅ ⟿ sbi5_lim := by
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_sub_nhds_zero_iff.1
  apply squeeze_zero_norm _ (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := 2 / 3) _)
  have := off_bound hlo hhi
  simp_rw [sbi5_trajectory hlo hhi]
  revert i
  tt
  grind

theorem sbi5_digraph_constant : Same .sbi sbi5_r (sbi5_x0 ρ) t sbi5_x0 ρ :=
  dc (sbi5_neighbors hlo hhi)

include hp

include hi in
theorem sbi5_oscillates_every_five :
    (∃ k, t ≤ k ∧ k ≤ t + 4 ∧ y₅ k i < sbi5_lim i) ∧
    ∃ k, t ≤ k ∧ k ≤ t + 4 ∧ sbi5_lim i < y₅ k i := by
  -- the backward recurrence of the complex modes, and two consecutive offsets never both vanish
  have h t : Δ t = (9 - ρ⁻¹) * Δ (t + 1) - 60 * ρ * Δ (t + 2) ∧ (Δ t, Δ (t + 1)) ≠ 0 := by
    simp_rw [sbi5_trajectory hlo hhi]
    revert i
    induction t <;> tt
  constructor
  all_goals
    by_contra! h'
    have s (k : Fin 5) := h' (t + k)
    simp [Fin.forall_fin_succ] at s h
    apply (h t).2 <;>
      nlinarith [h t, h (t + 1), h (t + 2), inv_strictAnti₀ (by linarith) hhi]

-- No fixed state and no pseudo-stability.
def I5 := osc 1 (sbi5_tendsto hlo hhi) fun t => by
  grind [sbi5_oscillates_every_five hlo hhi hp t 1 (by simp)]

theorem sbi5_not_fixedFrom : ¬FixedFrom y₅ t := (I5 hlo hhi hp).1

theorem sbi5_not_pseudoStableAfter xinf t : ¬PseudoStableAfter y₅ xinf t :=
  (I5 hlo hhi hp).2
end

-- The refutation given by the five-agent SBI system.
def RR5 := sbi5_root_exists.elim fun _ h => refute (sbi5_neighbors h.1 h.2.1)
  (I5 h.1 h.2.1 h.2.2)

theorem not_conjecture23_sbi_five : ¬Conjecture23ForAgents .sbi 5 := RR5.1

theorem not_theorem64iv_sbi_five : ¬Theorem64ivForAgents .sbi 5 := RR5.2.1

/-! ### The near-homogeneous family, with parameter `ρ` -/

section
variable (h0 : 0 < ρ) (h1 : ρ ≤ 1)
include h0 h1

theorem sbc5Family_closed_form (t) : traj .sbc (sbc5Family_r ρ) (sbc5Family_x0 ρ) t =
    Mode sbc5_lim sbc5_v sbc5Rate ^ t * ρ := by tt

theorem sbc5Family_neighbors (t) : neighbors .sbc (sbc5Family_r ρ)
    (traj .sbc (sbc5Family_r ρ) (sbc5Family_x0 ρ) t) =
      T₅ := by
  rw [sbc5Family_closed_form h0 h1]
  tt
end

theorem sbc5_near_homogeneous ε (hε : 0 < ε) :
    ∃ r x₀,
      AllPos r ∧
      (∀ i j, r i < (1 + ε) * r j) ∧
      r 0 < r 1 ∧
      (∀ t, Same .sbc r x₀ t x₀) ∧
      traj .sbc r x₀ ⟿ sbc5_lim ∧
      O traj .sbc r x₀ :=
  have ⟨δ, h, h'⟩ := exists_pos_mul_lt hε (3 + ε)
  have h1 := by nlinarith
  have := mul_pos hε h
  have f := sys sbc5Rate (sbc5Family_closed_form h h1) sbc5_lim
  ⟨_, _, by tt, by tt, by tt, fun _ => dc (sbc5Family_neighbors h h1), f.1, f.2.2.2⟩

/-! ### Equi-topology neighbourhoods and convergent trajectories (Lemmas 4.2 and 4.8) -/

variable (m : Model) {n} (r x₀ xinf : V n) (hconv : traj m r x₀ ⟿ xinf)
  (hε : AllPos (equiTopologyDistance r xinf))

theorem proximityDigraph_eq_of_equiTopologyNbhd (h : EquiTopologyNbhd r x₀ xinf) :
    proximityDigraph m r xinf = proximityDigraph m r x₀ := by
  simp [proximityDigraph, nb_eq h]

include hε

/-- Near a vector of positive equi-topology distances the neighbourhoods are constant. -/
theorem ev : ∀ᶠ y in nhds xinf, neighbors m r y = neighbors m r xinf := by
  filter_upwards [set_pi_mem_nhds Set.finite_univ fun i _ => Metric.ball_mem_nhds _ (hε i)]
  grind [nb_eq, EquiTopologyNbhd, Real.ball_eq_Ioo]

include hconv

theorem eventually_constant_of_tendsto :
    ∃ T, ∀ t, T ≤ t → Same m r x₀ t xinf := by
  apply Filter.eventually_atTop.1
  filter_upwards [hconv.eventually (ev m r xinf hε)]
  simp_all [proximityDigraph]

theorem fvct_eq_and_equilibrium_of_tendsto :
    (∃ T, ∀ t, T ≤ t → fvct m r (traj m r x₀ t) = xinf) ∧ step m r xinf = xinf := by
  have E := ev m r xinf hε
  have ⟨T, hT⟩ := Filter.eventually_atTop.1 (hconv.eventually E)
  constructor
  use T
  intro t ht
  apply fv _ hconv
  simp_all [traj, step, adjMatrix, ht.trans]
  apply isFixedPt_of_tendsto_iterate hconv
  apply (continuousAt_congr (E.mono fun y hy => by rw [step, adjMatrix, hy])).2
  fun_prop

end HK
