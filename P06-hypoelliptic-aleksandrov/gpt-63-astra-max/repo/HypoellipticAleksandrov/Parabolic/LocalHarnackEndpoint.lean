module

public import HypoellipticAleksandrov.Parabolic.ForwardPropagationGeometry
public import HypoellipticAleksandrov.Parabolic.ScalingMeasure
public import Mathlib.Topology.Order.Compact

/-!
# Compact weighted peak selection

This file records the terminal-inclusive compact selection used in the
parabolic Krylov--Safonov peak argument.  Its boxes are coordinate cubes.
-/

@[expose] public noncomputable section

namespace HypoellipticAleksandrov.Parabolic

open Set

section
variable {d : ℕ}

/-- The coordinate sup norm on a velocity vector. -/
def velocitySupNorm (v : PDE.Vec d) : Real :=
  ↑(Finset.univ.sup fun i : Fin d => ‖v i‖₊)

/-- The terminal-inclusive closed backward parabolic coordinate box. -/
def backwardParabolicClosedBox (r terminalTime : Real)
    (v0 : PDE.Vec d) : Set (TimeVelocity d) :=
  Set.Icc (terminalTime - r ^ 2) terminalTime ×ˢ velocityClosedCube v0 r

/-- The backward parabolic radius relative to a terminal time and velocity. -/
def backwardParabolicRadius (terminalTime : Real) (v0 : PDE.Vec d)
    (z : TimeVelocity d) : Real :=
  max (velocitySupNorm (z.2 - v0)) (Real.sqrt (terminalTime - z.1))

/-- The compact-selection weight used by the backward peak argument. -/
def weightedBackwardPeak (m : Nat) (terminalTime : Real)
    (v0 : PDE.Vec d) (u : TimeVelocity d → Real) (z : TimeVelocity d) : Real :=
  (1 - backwardParabolicRadius terminalTime v0 z) ^ m * u z

/-- The coordinate sup norm agrees with the native finite-product norm. -/
theorem velocitySupNorm_eq_norm (v : PDE.Vec d) :
    velocitySupNorm v = ‖v‖ := rfl

/-- Membership in a coordinate cube is precisely a coordinate-sup bound. -/
theorem mem_velocityClosedCube_iff_velocitySupNorm_sub_le
    {v v0 : PDE.Vec d} {r} (hr : 0 ≤ r) :
    v ∈ velocityClosedCube v0 r ↔ velocitySupNorm (v - v0) ≤ r := by
  constructor
  · intro hv
    rw [velocitySupNorm_eq_norm, pi_norm_le_iff_of_nonneg hr]
    intro i
    exact hv i
  · intro hv i
    exact (pi_norm_le_iff_of_nonneg hr).mp hv i

/-- Membership in a terminal-inclusive backward box. -/
theorem mem_backwardParabolicClosedBox_iff {r terminalTime t}
    {v0 v : PDE.Vec d} :
    (t, v) ∈ backwardParabolicClosedBox r terminalTime v0 ↔
      terminalTime - r ^ 2 ≤ t ∧ t ≤ terminalTime ∧ v ∈ velocityClosedCube v0 r := by
  constructor
  · rintro ⟨⟨ht0, ht⟩, hv⟩
    exact ⟨ht0, ht, hv⟩
  · rintro ⟨ht0, ht, hv⟩
    exact ⟨⟨ht0, ht⟩, hv⟩

/-- The coordinate sup norm is continuous. -/
theorem continuous_velocitySupNorm :
    Continuous (velocitySupNorm : PDE.Vec d → Real) := continuous_norm

/-- A point in the half-gap box around a radius-`r0` point has radius at most
`(1 + r0) / 2`. -/
theorem backwardParabolicRadius_nested_le {t1 r0}
    {v1} (hpoint : (t1, v1) ∈ backwardParabolicClosedBox 1 4 0)
    (hr0 : r0 = backwardParabolicRadius 4 0 (t1, v1)) (hr0lt : r0 < 1)
    {z : TimeVelocity d}
    (hz : z ∈ backwardParabolicClosedBox ((1 - r0) / 2) t1 v1) :
    backwardParabolicRadius 4 0 z ≤ (1 + r0) / 2 := by
  let s := (1 - r0) / 2
  have hs : 0 ≤ s := by positivity
  have hr0nonneg : 0 ≤ r0 := by
    rw [hr0, backwardParabolicRadius]
    calc
      0 ≤ velocitySupNorm ((t1, v1).2 - 0) := by
        rw [velocitySupNorm_eq_norm]
        exact norm_nonneg _
      _ ≤ max (velocitySupNorm ((t1, v1).2 - 0)) (Real.sqrt (4 - (t1, v1).1)) :=
        le_max_left _ _
  have hv1 : velocitySupNorm v1 ≤ r0 := by
    rw [hr0, backwardParabolicRadius]
    convert le_max_left (velocitySupNorm v1) (Real.sqrt (4 - t1)) using 1
    simp
  have htime : Real.sqrt (4 - t1) ≤ r0 := by
    rw [hr0, backwardParabolicRadius]
    convert le_max_right (velocitySupNorm v1) (Real.sqrt (4 - t1)) using 1
    simp
  have htime_sq : 4 - t1 ≤ r0 ^ 2 := by
    have hnonneg := sub_nonneg.mpr (mem_backwardParabolicClosedBox_iff.mp hpoint).2.1
    calc
      4 - t1 = Real.sqrt (4 - t1) ^ 2 := (Real.sq_sqrt hnonneg).symm
      _ ≤ r0 ^ 2 := (sq_le_sq₀ (Real.sqrt_nonneg _) hr0nonneg).mpr htime
  rcases mem_backwardParabolicClosedBox_iff.mp hz with ⟨hztime, _, hzvel⟩
  have hzvel' := hzvel
  rw [mem_velocityClosedCube_iff_velocitySupNorm_sub_le hs] at hzvel'
  have hspace : velocitySupNorm z.2 ≤ (1 + r0) / 2 := by
    calc
      velocitySupNorm z.2 = ‖z.2‖ := velocitySupNorm_eq_norm _
      _ = ‖z.2 - v1 + v1‖ := by simp
      _ ≤ ‖z.2 - v1‖ + ‖v1‖ := norm_add_le _ _
      _ = velocitySupNorm (z.2 - v1) + velocitySupNorm v1 := rfl
      _ ≤ s + r0 := add_le_add hzvel' hv1
      _ = (1 + r0) / 2 := by ring
  have htime_arg : 4 - z.1 ≤ r0 ^ 2 + s ^ 2 := by
    change t1 - s ^ 2 ≤ z.1 at hztime
    nlinarith
  have htime' : Real.sqrt (4 - z.1) ≤ (1 + r0) / 2 := by
    have hsqrt : Real.sqrt (4 - z.1) ≤ r0 + s :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg hr0nonneg hs, by
        nlinarith [sq_nonneg (r0 - s)]⟩
    calc
      Real.sqrt (4 - z.1) ≤ r0 + s := hsqrt
      _ = (1 + r0) / 2 := by ring
  change max (velocitySupNorm (z.2 - 0)) (Real.sqrt (4 - z.1)) ≤ _
  simpa using max_le hspace htime'

private theorem backwardParabolicRadius_terminal_zero :
    backwardParabolicRadius 4 (0 : PDE.Vec d) (4, 0) = 0 := by
  simp [backwardParabolicRadius, velocitySupNorm_eq_norm]

/-- A continuous function which is positive at the terminal center has a
strictly interior weighted maximizer, together with the exact nested-box bound. -/
theorem exists_weighted_backward_peak m (hm : 0 < m) u
    (hu : ContinuousOn u
      (backwardParabolicClosedBox 1 4 0))
    (hu0 : 0 < u (4, 0)) :
    ∃ (t1 : Real) (v1 : PDE.Vec d) (r0 : Real),
      (t1, v1) ∈ backwardParabolicClosedBox 1 4 0 ∧
      r0 = backwardParabolicRadius 4 0 (t1, v1) ∧
      (∀ z ∈ backwardParabolicClosedBox 1 4 0,
        weightedBackwardPeak m 4 0 u z ≤
          weightedBackwardPeak m 4 0 u (t1, v1)) ∧
      r0 < 1 ∧
      u (4, 0) ≤ (1 - r0) ^ m * u (t1, v1) ∧
      0 < u (t1, v1) ∧
      ∀ z ∈ backwardParabolicClosedBox ((1 - r0) / 2) t1 v1,
        u z ≤ 2 ^ m * u (t1, v1) := by
  let K : Set (TimeVelocity d) := backwardParabolicClosedBox 1 4 0
  let W := weightedBackwardPeak m 4 0 u
  have hterminal : (4, 0) ∈ K := by
    rw [mem_backwardParabolicClosedBox_iff]
    constructor
    · norm_num
    constructor
    · norm_num
    simp
  have hW : ContinuousOn W K :=
    ((continuous_const.sub ((continuous_velocitySupNorm.comp (continuous_snd.sub continuous_const)).max
      (Real.continuous_sqrt.comp (continuous_const.sub continuous_fst)))).pow m).continuousOn.mul hu
  obtain ⟨z1, hz1, hmax⟩ := (isCompact_Icc.prod (isCompact_velocityClosedCube 0 1)).exists_isMaxOn ⟨_, hterminal⟩ hW
  let t1 := z1.1
  let v1 := z1.2
  let r0 := backwardParabolicRadius 4 0 z1
  have hterminal_value : W (4, 0) = u (4, 0) := by
    simp [W, weightedBackwardPeak, backwardParabolicRadius_terminal_zero]
  have hmax_terminal : u (4, 0) ≤ W z1 := by
    rw [← hterminal_value]
    exact hmax hterminal
  have hr0lt : r0 < 1 := by
    apply lt_of_le_of_ne (by
        rcases mem_backwardParabolicClosedBox_iff.mp hz1 with ⟨htlower, htupper, hv⟩
        apply max_le
        · rw [← mem_velocityClosedCube_iff_velocitySupNorm_sub_le zero_le_one]
          simpa using hv
        · apply Real.sqrt_le_one.mpr
          norm_num at htlower ⊢
          linarith)
    intro heq
    have hzero : W z1 = 0 := by simp [W, weightedBackwardPeak, r0, heq, hm.ne']
    linarith
  have hweighted := hmax_terminal
  have hu1 :=
    pos_of_mul_pos_right (hu0.trans_le hweighted) (pow_pos (by linarith) _).le
  refine ⟨t1, v1, r0, ?_, ?_, ?_, hr0lt, ?_, ?_, ?_⟩
  · exact hz1
  · rfl
  · intro z hz
    exact hmax hz
  · exact hweighted
  · exact hu1
  · intro z hz
    have hradius := backwardParabolicRadius_nested_le
      hz1 rfl hr0lt hz
    let s := (1 - r0) / 2
    have hspos : 0 < s := by positivity
    have hfactor : s ≤ 1 - backwardParabolicRadius 4 0 z := by
      dsimp [s]
      linarith
    have hfactor_nonneg :=
      hspos.le.trans hfactor
    have hsub : backwardParabolicClosedBox s t1 v1 ⊆ K := by
      intro y hy
      have hy_radius := backwardParabolicRadius_nested_le
        hz1 rfl hr0lt hy
      have hyvel : velocitySupNorm y.2 ≤ 1 := by
        calc
          velocitySupNorm y.2 ≤ backwardParabolicRadius 4 0 y := by
            rw [backwardParabolicRadius]
            convert le_max_left (velocitySupNorm y.2) (Real.sqrt (4 - y.1)) using 1
            simp
          _ ≤ (1 + r0) / 2 := hy_radius
          _ ≤ 1 := by linarith
      rcases mem_backwardParabolicClosedBox_iff.mp hy with ⟨_, hyupper, _⟩
      rw [mem_backwardParabolicClosedBox_iff]
      refine ⟨?_, hyupper.trans (mem_backwardParabolicClosedBox_iff.mp
        hz1).2.1, ?_⟩
      · have hsq := Real.sqrt_le_one.mp (by
          calc
            Real.sqrt (4 - y.1) ≤ backwardParabolicRadius 4 0 y := le_max_right _ _
            _ ≤ (1 + r0) / 2 := hy_radius
            _ ≤ 1 := by linarith)
        norm_num at hsq ⊢
        linarith
      · exact (mem_velocityClosedCube_iff_velocitySupNorm_sub_le zero_le_one).mpr (by
          simpa using hyvel)
    by_cases huz : 0 < u z
    · have hleft : s ^ m * u z ≤ (1 - backwardParabolicRadius 4 0 z) ^ m * u z :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hspos.le hfactor _) huz.le
      have hpeak :=
        hmax (hsub hz)
      have hmiddle : s ^ m * u z ≤ (1 - r0) ^ m * u z1 := by
        calc
          s ^ m * u z ≤ (1 - backwardParabolicRadius 4 0 z) ^ m * u z := hleft
          _ = weightedBackwardPeak m 4 0 u z := rfl
          _ ≤ weightedBackwardPeak m 4 0 u z1 := hpeak
          _ = (1 - r0) ^ m * u z1 := rfl
      apply le_of_mul_le_mul_left (a0 := pow_pos hspos m)
      calc
        s ^ m * u z ≤ (1 - r0) ^ m * u z1 := hmiddle
        _ = s ^ m * ((2 : Real) ^ m * u z1) := by
          rw [show 1 - r0 = 2 * ((1 - r0) / 2) by ring, mul_pow]
          ring
    · have huzle := le_of_not_gt huz
      have hrightpos : 0 < (2 : Real) ^ m * u z1 :=
        mul_pos (pow_pos (by norm_num) _) hu1
      linarith

end

open Filter

/-!
# Pure geometry for the local parabolic Harnack box

This module contains the fixed-box geometry used by the direct one-box
Krylov--Safonov Harnack argument.  In particular, the propagation corridors
end strictly before the terminal face of the open work box.
-/

/-- Times below the terminal face used to approach the normalized terminal value. -/
def localHarnackTerminalApprox (j : ℕ) : ℝ :=
  8 - (((j : ℝ) + 1)⁻¹)

/-- The elapsed time from a selected peak to an interior terminal approximation. -/
def selectedLocalHarnackForwardTime (t1 : ℝ) (j : ℕ) : ℝ :=
  localHarnackTerminalApprox j - t1

section
variable {d : ℕ}

/-- Lower coordinate faces for the target-dependent propagation corridor. -/
def localHarnackCorridorLower (v1 v : PDE.Vec d) : PDE.Vec d :=
  fun i => (min (v1 i) (v i) - 3) / 2

/-- Upper coordinate faces for the target-dependent propagation corridor. -/
def localHarnackCorridorUpper (v1 v : PDE.Vec d) : PDE.Vec d :=
  fun i => (max (v1 i) (v i) + 3) / 2

/-- The open normalized work box pulled back by translation from a peak time. -/
def localHarnackCorridorNeighborhood (t1 : ℝ) : Set (TimeVelocity d) :=
  parabolicAffine t1 (0 : PDE.Vec d) 1 ⁻¹' parabolicBox 2 2 0 0

/-- A terminal-inclusive backward box is the corresponding closed forward box. -/
theorem backwardParabolicClosedBox_eq_parabolicClosedBox
    s terminalTime (v0 : PDE.Vec d) :
    backwardParabolicClosedBox s terminalTime v0 =
      parabolicClosedBox 1 s (terminalTime - s ^ 2) v0 := by
  ext z
  rcases z with ⟨t, v⟩
  rw [mem_backwardParabolicClosedBox_iff, mem_parabolicClosedBox_iff]
  constructor <;> rintro ⟨hlower, hupper, hv⟩ <;>
    refine ⟨?_, ?_, hv⟩ <;> nlinarith

/-- The unit peak-selection box lies strictly inside the normalized open work box. -/
theorem backwardParabolicClosedBox_one_four_subset_normalizedOpenBox :
    backwardParabolicClosedBox 1 4 (0 : PDE.Vec d) ⊆
      parabolicBox 2 2 0 0 := by
  intro z hz
  rcases z with ⟨t, v⟩
  rw [mem_backwardParabolicClosedBox_iff] at hz
  rw [mem_parabolicBox_iff]
  refine ⟨?_, ?_, ?_⟩
  · linarith [hz.1]
  · norm_num
    linarith [hz.2.1]
  · intro i
    have hvi := hz.2.2 i
    exact hvi.trans_lt (by norm_num : (1 : ℝ) < 2)

private theorem selected_peak_radius_nonneg {t1 r0} {v1}
    (hr0 : r0 = backwardParabolicRadius 4 (0 : PDE.Vec d) (t1, v1)) :
    0 ≤ r0 := by
  rw [hr0, backwardParabolicRadius]
  simp

private theorem selected_peak_time_bounds {t1} {v1}
    (hpoint : (t1, v1) ∈ backwardParabolicClosedBox 1 4 (0 : PDE.Vec d)) :
    3 ≤ t1 ∧ t1 ≤ 4 := by
  rw [mem_backwardParabolicClosedBox_iff] at hpoint
  norm_num at hpoint
  exact ⟨hpoint.1, hpoint.2.1⟩

/-- The selected peak velocity has strict normalized-cube margin. -/
theorem selected_peak_velocity_mem_velocityCube_one
    {t1 r0} {v1}
    (_hpoint : (t1, v1) ∈ backwardParabolicClosedBox 1 4 0)
    (hr0 : r0 = backwardParabolicRadius 4 0 (t1, v1))
    (hr0lt : r0 < 1) :
    v1 ∈ velocityCube (0 : PDE.Vec d) 1 := by
  have hnorm : velocitySupNorm v1 ≤ r0 := by
    rw [hr0, backwardParabolicRadius]
    simp
  intro i
  simpa using
    ((pi_norm_le_iff_of_nonneg (selected_peak_radius_nonneg hr0)).mp hnorm i).trans_lt hr0lt

end

/-- The selected half-gap radius is positive. -/
theorem selected_backward_radius_pos {r0 : ℝ} (hr0lt : r0 < 1) :
    0 < (1 - r0) / 2 := by
  linarith

theorem selected_backwardParabolicClosedBox_subset_normalizedOpenBox {d}
    {t1 r0} {v1}
    (hpoint : (t1, v1) ∈ backwardParabolicClosedBox 1 4 0)
    (hr0 : r0 = backwardParabolicRadius 4 (0 : PDE.Vec d) (t1, v1))
    (hr0lt : r0 < 1) :
    backwardParabolicClosedBox ((1 - r0) / 2) t1 v1 ⊆
      parabolicBox 2 2 0 0 := by
  let s := (1 - r0) / 2
  have hspos : 0 < s := selected_backward_radius_pos hr0lt
  have hsle : s ≤ 1 / 2 := by
    dsimp [s]
    have hr0nonneg := selected_peak_radius_nonneg hr0
    linarith
  have hsq : s ^ 2 ≤ 1 / 4 := by nlinarith
  have ht1 := selected_peak_time_bounds hpoint
  intro z hz
  rcases z with ⟨t, v⟩
  rw [mem_backwardParabolicClosedBox_iff] at hz
  rw [mem_parabolicBox_iff]
  refine ⟨?_, ?_, ?_⟩
  · have htLower : t1 - s ^ 2 ≤ t := by simpa using hz.1
    nlinarith [htLower]
  · linarith
  · intro i
    have hzv := hz.2.2 i
    have hv1i := by simpa using
      (selected_peak_velocity_mem_velocityCube_one hpoint hr0 hr0lt) i
    have habs := by
      calc
        |v i| = |v i - v1 i + v1 i| := by
          apply congrArg abs
          ring
        _ ≤ |v i - v1 i| + |v1 i| := abs_add_le _ _
    have hbound : |v i| ≤ s + |v1 i| := by
      calc
        |v i| ≤ |v i - v1 i| + |v1 i| := habs
        _ ≤ s + |v1 i| := by
          gcongr
    have hlt : |v i| < 2 := by
      calc
        |v i| ≤ s + |v1 i| := hbound
        _ < 1 / 2 + 1 := add_lt_add_of_le_of_lt hsle hv1i
        _ < 2 := by norm_num
    simpa only [Pi.zero_apply, sub_zero] using hlt

/-- Every interior terminal approximation is at least seven. -/
theorem localHarnackTerminalApprox_seven_le j :
    7 ≤ localHarnackTerminalApprox j := by
  unfold localHarnackTerminalApprox
  have hpos : 0 < (j : ℝ) + 1 := by positivity
  have hle : ((j : ℝ) + 1)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hpos]
    linarith
  linarith

/-- Every interior terminal approximation is strictly below the terminal face. -/
theorem localHarnackTerminalApprox_lt_eight j :
    localHarnackTerminalApprox j < 8 := by
  unfold localHarnackTerminalApprox
  have hpos : 0 < ((j : ℝ) + 1)⁻¹ := by positivity
  linarith

/-- The interior terminal approximations converge to the terminal time. -/
theorem tendsto_localHarnackTerminalApprox :
    Tendsto localHarnackTerminalApprox atTop (nhds 8) := by
  change Tendsto (fun j : ℕ => 8 - ((j : ℝ) + 1)⁻¹) atTop (nhds 8)
  simpa using (tendsto_const_nhds (x := (8 : ℝ))).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat)

/-- An interior terminal approximation at an open target velocity lies in the work box. -/
theorem localHarnackTerminalApprox_mem_normalizedOpenBox {d}
    {v} j (hv : v ∈ velocityCube (0 : PDE.Vec d) 1) :
    (localHarnackTerminalApprox j, v) ∈ parabolicBox 2 2 0 0 := by
  rw [mem_parabolicBox_iff]
  refine ⟨?_, ?_, ?_⟩
  · linarith [localHarnackTerminalApprox_seven_le j]
  · norm_num
    exact localHarnackTerminalApprox_lt_eight j
  · intro i
    have hvi := hv i
    exact hvi.trans (by norm_num : (1 : ℝ) < 2)

/-- Translating the selected elapsed time recovers the terminal approximation. -/
theorem selectedLocalHarnackForwardTime_eq {t1} j :
    t1 + selectedLocalHarnackForwardTime t1 j = localHarnackTerminalApprox j := by
  unfold selectedLocalHarnackForwardTime
  ring

section
variable {d : ℕ}

/-- The selected peak and an open target determine a closed propagation corridor. -/
theorem selected_localHarnack_corridor
    {t1 r0} {v1 v} {j}
    (hpoint : (t1, v1) ∈ backwardParabolicClosedBox 1 4 0)
    (hr0 : r0 = backwardParabolicRadius 4 0 (t1, v1))
    (hr0lt : r0 < 1)
    (hv : v ∈ velocityCube (0 : PDE.Vec d) 1) :
    let tau := selectedLocalHarnackForwardTime t1 j
    let lower := localHarnackCorridorLower v1 v
    let upper := localHarnackCorridorUpper v1 v
    2 < tau ∧ tau ≤ 8 ∧
      (∀ i, 2 < upper i - lower i ∧ upper i - lower i ≤ 4) ∧
      (∀ i, lower i + 1 ≤ v1 i ∧ v1 i < upper i - 1) ∧
      (∀ i, lower i + 1 < v i ∧ v i < upper i - 1) ∧
      parabolicClosedRectangle tau lower upper ⊆
        localHarnackCorridorNeighborhood t1 := by
  have ht1 := selected_peak_time_bounds hpoint
  have hseven := localHarnackTerminalApprox_seven_le j
  have height := localHarnackTerminalApprox_lt_eight j
  have hfaces :
    (∀ i, 2 < localHarnackCorridorUpper v1 v i - localHarnackCorridorLower v1 v i ∧
      localHarnackCorridorUpper v1 v i - localHarnackCorridorLower v1 v i ≤ 4) ∧
    (∀ i, localHarnackCorridorLower v1 v i + 1 ≤ v1 i ∧
      v1 i < localHarnackCorridorUpper v1 v i - 1) ∧
    (∀ i, localHarnackCorridorLower v1 v i + 1 < v i ∧
      v i < localHarnackCorridorUpper v1 v i - 1) ∧
    (∀ i, -2 < localHarnackCorridorLower v1 v i ∧
      localHarnackCorridorUpper v1 v i < 2) := by
    have hv1 := selected_peak_velocity_mem_velocityCube_one hpoint hr0 hr0lt
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hv1i := by simpa only [Pi.zero_apply, sub_zero] using hv1 i
      have hvi := by simpa only [Pi.zero_apply, sub_zero] using hv i
      dsimp only [localHarnackCorridorLower, localHarnackCorridorUpper]
      have hmin : min (v1 i) (v i) ≤ max (v1 i) (v i) := min_le_max
      have hspan : max (v1 i) (v i) - min (v1 i) (v i) < 2 := by
        have hv1bounds := abs_lt.mp hv1i
        have hvbounds := abs_lt.mp hvi
        have hmin_lower := lt_min hv1bounds.1 hvbounds.1
        have hmax_upper := max_lt hv1bounds.2 hvbounds.2
        linarith
      constructor <;> linarith
    · intro i
      have hv1i := by simpa only [Pi.zero_apply, sub_zero] using hv1 i
      have hvi := by simpa using hv i
      have hv1bounds := abs_lt.mp hv1i
      have hvbounds := abs_lt.mp hvi
      dsimp only [localHarnackCorridorLower, localHarnackCorridorUpper]
      have hmin : min (v1 i) (v i) ≤ v1 i := min_le_left _ _
      have hmax : v1 i ≤ max (v1 i) (v i) := le_max_left _ _
      constructor <;> linarith [hv1bounds.1, hv1bounds.2, hvbounds.1, hvbounds.2]
    · intro i
      have hv1i := by simpa using hv1 i
      have hvi := by simpa using hv i
      have hv1bounds := abs_lt.mp hv1i
      have hvbounds := abs_lt.mp hvi
      dsimp only [localHarnackCorridorLower, localHarnackCorridorUpper]
      have hmin : min (v1 i) (v i) ≤ v i := min_le_right _ _
      have hmax : v i ≤ max (v1 i) (v i) := le_max_right _ _
      constructor <;> linarith [hv1bounds.1, hv1bounds.2, hvbounds.1, hvbounds.2]
    · intro i
      have hv1i := by simpa using hv1 i
      have hvi := by simpa using hv i
      have hv1bounds := abs_lt.mp hv1i
      have hvbounds := abs_lt.mp hvi
      dsimp only [localHarnackCorridorLower, localHarnackCorridorUpper]
      have hmin_lower := lt_min hv1bounds.1 hvbounds.1
      have hmax_upper := max_lt hv1bounds.2 hvbounds.2
      constructor <;> linarith
  refine ⟨?_, ?_, hfaces.1, hfaces.2.1, hfaces.2.2.1, ?_⟩
  · unfold selectedLocalHarnackForwardTime
    linarith
  · unfold selectedLocalHarnackForwardTime
    linarith
  · intro z hz
    rcases z with ⟨t, w⟩
    rw [mem_parabolicClosedRectangle_iff] at hz
    change _ ∈ parabolicBox 2 2 0 0
    rw [mem_parabolicBox_iff]
    refine ⟨?_, ?_, ?_⟩
    · dsimp [parabolicAffine]
      linarith [ht1.1, hz.1]
    · dsimp [parabolicAffine]
      have htUpper := hz.2.1
      have hsum : t1 + selectedLocalHarnackForwardTime t1 j =
          localHarnackTerminalApprox j := selectedLocalHarnackForwardTime_eq j
      norm_num
      linarith
    · intro i
      have hwi := hz.2.2 i
      have hface := hfaces.2.2.2 i
      dsimp [parabolicAffine]
      simpa using
        abs_lt.mpr ⟨hface.1.trans_le hwi.1, hwi.2.trans_lt hface.2⟩

private theorem mem_parabolicAffine_localHarnackClosedBox_iff
    {t0 r t} {v0 w : PDE.Vec d} (hr : 0 < r) :
    parabolicAffine (t0 - r ^ 2) v0 (r / 2) (t, w) ∈
        parabolicClosedBox 2 r (t0 - r ^ 2) v0 ↔
      (t, w) ∈ parabolicClosedBox 2 2 0 0 := by
  have hscale : 0 < r / 2 := by linarith
  rw [mem_parabolicClosedBox_iff, mem_parabolicClosedBox_iff]
  dsimp [parabolicAffine]
  constructor
  · rintro ⟨htlower, htupper, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hscale]
    · norm_num at htupper ⊢
      nlinarith [sq_pos_of_pos hscale]
    · intro i
      have hwi := hw i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwi ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hscale] at hwi
      have : |w i| ≤ 2 := by
        have hrscale : r / 2 * 2 = r := by ring
        exact le_of_mul_le_mul_left (by rw [hrscale]; exact hwi) hscale
      simpa only [sub_zero] using this
  · rintro ⟨htlower, htupper, hw⟩
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [sq_pos_of_pos hscale]
    · norm_num at htupper ⊢
      nlinarith [sq_pos_of_pos hscale]
    · intro i
      have hwi := hw i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwi ⊢
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hscale]
      have : |w i| * (r / 2) ≤ 2 * (r / 2) :=
        mul_le_mul_of_nonneg_right (by simpa using hwi) hscale.le
      nlinarith

/-- The public radius-two closed Harnack box has the exact normalized affine preimage. -/
theorem parabolicAffine_preimage_localHarnackClosedBox
    {t0 r} {v0 : PDE.Vec d} (hr : 0 < r) :
    parabolicAffine (t0 - r ^ 2) v0 (r / 2) ⁻¹'
        parabolicClosedBox 2 r (t0 - r ^ 2) v0 =
      parabolicClosedBox 2 2 0 0 := by
  ext z
  rcases z with ⟨t, w⟩
  exact mem_parabolicAffine_localHarnackClosedBox_iff hr

/-- The normalized Harnack source maps to the public source point. -/
@[simp] theorem parabolicAffine_localHarnack_source
    t0 r (v0 : PDE.Vec d) :
    parabolicAffine (t0 - r ^ 2) v0 (r / 2) (4, 0) = (t0, v0) := by
  ext
  · simp [parabolicAffine]
    ring
  · simp [parabolicAffine]

end

/-!
# Endpoint continuity for the local parabolic Harnack box

This module transports closed-box scalar continuity through the normalized
parabolic affine map and records the resulting terminal-face limit.
-/

end HypoellipticAleksandrov.Parabolic
