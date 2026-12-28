import Mathlib

/-!
# Heterogeneous Hegselmann–Krause dynamics: definitions and generic theory

The first part restates the definitions of `Challenge.lean`; every one elaborates to the same term as
there. The second part is the theory shared by the explicit systems of `Solution.lean`:

* `nb_eq`: the neighbourhoods do not change on the equi-topology neighbourhood (Lemma 4.2);
* `Run`, `adj`, `run`: a division-free criterion for a closed form to be the trajectory;
* `fv`: the final value at constant topology along a convergent trajectory;
* `osc`: an agent that keeps changing sides of its limit excludes fixed states and pseudo-stability;
* `tt`: the tactic that checks every table, closed form and side condition of the explicit systems;
* `sys`: limit, final value, per-step factor and oscillation of a system with a single mode;
* `dc`, `refute`: consequences of a constant table of neighbourhoods.
-/

noncomputable section

namespace HK

open Matrix

/-- The opinion vectors (and bounds vectors) of `n` agents. -/
notation "V" n => Fin n → ℝ

/-! ### The models (Mirtabatabaei–Bullo §2) -/

/-- The two models: synchronized bounded confidence and synchronized bounded influence. -/
inductive Model
  | sbc
  | sbi

variable (m : Model) {n} (r : V n) (x : ℕ → V n) (y : V n) (i j : Fin n) (ρ : ℝ) (t : ℕ)

/-- The bound deciding whether `j` is an out-neighbour of `i`: `r i` (SBC) or `r j` (SBI). -/
def Model.bound :=
  match m with
  | .sbc => r i
  | .sbi => r j

/-- `N_i(y)`: the out-neighbours of `i` at the opinion vector `y`, `{j : |y_i − y_j| ≤ r_i}` in the
SBC model and `{j : |y_i − y_j| ≤ r_j}` in the SBI model. -/
def neighbors := Finset.univ.filter fun j => |y i - y j| ≤ m.bound r i j

/-- The proximity digraph `G_r(y)`: an arc from `i` to `j` iff `j ∈ N_i(y)`. -/
def proximityDigraph := Digraph.mk fun i j => j ∈ neighbors m r y i

/-- The adjacency matrix `A(y)`: `a_ij = 1/|N_i(y)|` if `j ∈ N_i(y)`, else `0`. -/
def adjMatrix :=
  Matrix.of fun i j => if j ∈ neighbors m r y i then 1 / ((neighbors m r y i).card : ℝ) else 0

/-- One synchronous update, (2.1): `y ↦ A(y) y`. -/
def step := adjMatrix m r y *ᵥ y

/-- The trajectory from the initial opinion vector `y`: `x(t) = stepᵗ y`. -/
def traj := (step m r)^[t] y

/-- `x` is in a fixed state from `τ` on: `x(t) = x(τ)` for every `t ≥ τ`. -/
def FixedFrom τ := ∀ t, τ ≤ t → x t = x τ

/-- Convergence of a trajectory. -/
notation X " ⟿ " L:max => Filter.Tendsto X Filter.atTop (nhds L)

/-- Pseudo-stable behaviour after `τ` towards `y` (Mirtabatabaei–Bullo (2.2)): `x` converges to
`y`, and the agents split into two non-empty classes `F` and `C` such that for every `t ≥ τ` the
agents of `F` sit at their limits and each agent of `C` moves strictly towards its limit from one
side: `x_i(t) < x_i(t+1) < y_i` or `x_i(t) > x_i(t+1) > y_i`. -/
def PseudoStableAfter τ :=
  x ⟿ y ∧
    ∃ F C, Finset.Nonempty F ∧ Finset.Nonempty C ∧ Disjoint F C ∧ F ∪ C = Finset.univ ∧
      ∀ t, τ ≤ t →
        (∀ i ∈ F, x t i = y i) ∧
        ∀ i ∈ C, x t i < x (t + 1) i ∧ x (t + 1) i < y i ∨
          x t i > x (t + 1) i ∧ x (t + 1) i > y i

/-! ### The conjectures and the theorem, as statements about one model and about both -/

/-- The proximity digraph at time `t` along the trajectory from `x` is the one at `y`. -/
notation "Same" m:max r:max x:max t:max y =>
  proximityDigraph m r (traj m r x t) = proximityDigraph m r y

set_option quotPrecheck false
/-- Every component of `v` is positive. -/
notation "AllPos" v:max => ∀ i, 0 < v i

/-- The proximity digraph along the trajectory from `x` is constant from `τ` on. -/
local notation "ConstantFrom" r:max x:max τ:max => ∀ t, τ ≤ t → Same m r x t traj m r x τ

/-- Conjecture 2.2 (constant topology in finite time) for the model `m` and `n` agents: for every
positive bounds vector and every initial opinion vector there is a finite time after which the
proximity digraph is constant. -/
def Conjecture22ForAgents (n) :=
  ∀ r x₀ : V n, AllPos r →
    ∃ τ, ConstantFrom r x₀ τ

/-- Conjecture 2.2 for the model `m` and every number of agents. -/
def Conjecture22For := ∀ n, Conjecture22ForAgents m n

/-- Conjecture 2.2 for any SBC or SBI system. -/
def Conjecture22 := ∀ m, Conjecture22For m

/-- Conjecture 2.3 (pseudo-stable behaviour) for the model `m` and `n` agents: every trajectory
reaches a fixed state in finite time or is pseudo-stable after some finite time. -/
def Conjecture23ForAgents (n) :=
  ∀ r x₀ : V n, AllPos r →
    ∃ τ, FixedFrom (traj m r x₀) τ ∨ ∃ xinf, PseudoStableAfter (traj m r x₀) xinf τ

/-- Conjecture 2.3 for the model `m` and every number of agents. -/
def Conjecture23For := ∀ n, Conjecture23ForAgents m n

/-- Conjecture 2.3 for any SBC or SBI system. -/
def Conjecture23 := ∀ m, Conjecture23For m

/-- Theorem 6.4(iv) for the model `m` and `n` agents, read literally: if the proximity digraph of a
trajectory is constant from `τ` on, the trajectory is pseudo-stable from some `t₂ ≥ τ` on (already
false for a trajectory frozen from the start, since both classes of (2.2) must be non-empty). -/
def Theorem64ivLiteralForAgents (n) :=
  ∀ r x₀ : V n, AllPos r →
    ∀ τ, ConstantFrom r x₀ τ →
      ∃ t₂, τ ≤ t₂ ∧ ∃ xinf, PseudoStableAfter (traj m r x₀) xinf t₂

/-- Theorem 6.4(iv) for the model `m` and every number of agents, read literally. -/
def Theorem64ivLiteralFor := ∀ n, Theorem64ivLiteralForAgents m n

/-- Theorem 6.4(iv) for the model `m` and `n` agents, the reading that also admits a trajectory in a
fixed state from `t₂` on. -/
def Theorem64ivForAgents (n) :=
  ∀ r x₀ : V n, AllPos r →
    ∀ τ, ConstantFrom r x₀ τ →
      ∃ t₂, τ ≤ t₂ ∧
        (FixedFrom (traj m r x₀) t₂ ∨ ∃ xinf, PseudoStableAfter (traj m r x₀) xinf t₂)

/-- Theorem 6.4(iv) for the model `m` and every number of agents, the reading admitting fixed states. -/
def Theorem64ivFor := ∀ n, Theorem64ivForAgents m n

/-- Theorem 6.4(iv), literal reading, for any SBC or SBI system. -/
def Theorem64ivLiteral := ∀ m, Theorem64ivLiteralFor m

/-- Theorem 6.4(iv), the reading admitting fixed states, for any SBC or SBI system. -/
def Theorem64iv := ∀ m, Theorem64ivFor m

/-! ### Final value, per-step factor, equi-topology distance (Definitions 3.1, 6.1, 4.1) -/

/-- Definition 3.1: the final value at constant topology, `fvct(y) = lim_{t→∞} A(y)ᵗ y` (the limit
of the trajectory from `y` whose topology is held fixed; `limUnder` is that limit when it exists). -/
def fvct := Filter.limUnder Filter.atTop fun t => adjMatrix m r y ^ t *ᵥ y

/-- Definition 6.1: the per-step convergence factor of agent `i` at time `t` along `x`,
`(x_i(t+1) − fvct_i(x(t))) / (x_i(t) − fvct_i(x(t)))`. -/
def perStepFactor := (x (t + 1) i - fvct m r (x t) i) / (x t i - fvct m r (x t) i)

/-- Definition 4.1(i): the equi-topology distance
`ε_i(y) = ½ · min {||y_i − y_j| − R| : j ≠ i, R ∈ {r_i, r_j}}` (for `n = 1` the set is empty and
`sInf ∅ = 0` on `ℝ`). -/
def equiTopologyDistance :=
  1 / 2 * sInf {d | ∃ j ≠ i, d = |(|y i - y j|) - r i| ∨ d = |(|y i - y j|) - r j|}

/-- `z` lies in the equi-topology neighbourhood of `y` (Definition 4.1(i)): `|z_i − y_i| < ε_i(y)`
where `ε_i(y) > 0`, and `|z_i − y_i| = ε_i(y)` where `ε_i(y) = 0`. -/
def EquiTopologyNbhd (z : V n) :=
  ∀ i, (0 < equiTopologyDistance r y i → |z i - y i| < equiTopologyDistance r y i) ∧
    (equiTopologyDistance r y i = 0 → |z i - y i| = equiTopologyDistance r y i)

/-! ### The four systems of Hegarty–Ognissanti–Wedin (their §2–§5) -/

/-- Their §2, SBC, seven agents: the initial opinions. -/
def sbc7_x0 : V 7 := ![0, 38, 69, 84, 99, 130, 168]
/-- Their §2: the confidence bounds. -/
def sbc7_r : V 7 := ![18, 42, 48, 12, 48, 42, 18]
/-- Their §2: the limit. -/
def sbc7_lim : V 7 := ![0, 36, 72, 84, 96, 132, 168]
/-- Their §2: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
def sbc7_v : V 7 := ![0, 2, -3, 0, 3, -2, 0]

/-- Their §3: `λ = (1 − √5)/8`, the rate of the two SBI systems. -/
def sbiRate := (1 - √5) / 8

/-- Their §3, SBI, seven agents: the initial opinions, with `φ = (1 + √5)/2`. -/
def sbi7_x0 : V 7 :=
  ![0, 15 / 2, 10 - Real.goldenRatio / 2, 11, 12 + Real.goldenRatio / 2, 29 / 2, 22]
/-- Their §3: the influence bounds. -/
def sbi7_r : V 7 := ![8, 4, 4, 8, 4, 4, 8]
/-- Their §3: the limit. -/
def sbi7_lim : V 7 := ![0, 7, 10, 11, 12, 15, 22]
/-- Their §3 and §5: the offset direction, `x(t) = x_∞ + (λᵗ/2) v` in §3 and `x_∞ + λᵗ v` in §5. -/
def sbi_v : V 7 := ![0, 1, -Real.goldenRatio, 0, Real.goldenRatio, -1, 0]

/-- Their §4, SBC, six agents: the initial opinions. -/
def sbc6_x0 : V 6 := ![0, 22, 37, 103, 118, 140]
/-- Their §4: the confidence bounds. -/
def sbc6_r : V 6 := ![10, 70, 70, 70, 70, 10]
/-- Their §4: the limit. -/
def sbc6_lim : V 6 := ![0, 20, 40, 100, 120, 140]
/-- Their §4: the offset direction, `x(t) = x_∞ + (−1/6)ᵗ v`. -/
def sbc6_v : V 6 := ![0, 2, -3, 3, -2, 0]

/-- Their §5, SBI, seven agents: the initial opinions. -/
def sbi7b_x0 : V 7 := ![0, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
/-- Their §5: the influence bounds. -/
def sbi7b_r : V 7 := ![85, 35, 35, 75, 35, 35, 85]
/-- Their §5: the limit. -/
def sbi7b_lim : V 7 := ![0, 70, 100, 110, 120, 150, 220]

/-! ### Two smaller constant-digraph systems (this development) -/

/-- Five SBC agents: the rate `(1 − √2)/3`. -/
def sbc5Rate := (1 - √2) / 3
/-- Five SBC agents: the initial opinions `(0, 7, 12 − √2, 19, 24)`. -/
def sbc5_x0 : V 5 := ![0, 7, 12 - √2, 19, 24]
/-- Five SBC agents: the confidence bounds. -/
def sbc5_r : V 5 := ![3, 9, 9, 9, 3]
/-- Five SBC agents: the limit. -/
def sbc5_lim : V 5 := ![0, 6, 12, 18, 24]
/-- Five SBC agents: the offset direction, `x(t) = x_∞ + ((1 − √2)/3)ᵗ v`. -/
def sbc5_v : V 5 := ![0, 1, -√2, 1, 0]

/-- Six SBI agents: the rate `(13 − √249)/40`. -/
def sbi6Rate := (13 - √249) / 40
/-- Six SBI agents: the initial opinions `x_∞ + v`. -/
def sbi6_x0 : V 6 :=
  ![0, 25 + 10 / 16, 31 + (-5 - √249) / 16, 44 + 8 / 16, 55 + 10 / 16, 90]
/-- Six SBI agents: the influence bounds. -/
def sbi6_r : V 6 := ![45, 18, 27, 45 / 2, 27, 54]
/-- Six SBI agents: the limit. -/
def sbi6_lim : V 6 := ![0, 25, 31, 44, 55, 90]
/-- Six SBI agents: the offset direction, `x(t) = x_∞ + ((13 − √249)/40)ᵗ v`. -/
def sbi6_v : V 6 := ![0, 10 / 16, (-5 - √249) / 16, 8 / 16, 10 / 16, 0]

/-! ### The two spectator systems (their §4 and §5, against Theorem 6.4(iii)(b)) -/

/-- Their §4 with a spectator at `210` (`r = 100`) and two beacons at `280`, `300` (`r = 10`): the
initial opinions. -/
def sbc9_x0 : V 9 := ![0, 22, 37, 103, 118, 140, 210, 280, 300]
/-- Their §4 with the spectator and the beacons: the confidence bounds. -/
def sbc9_r : V 9 := ![10, 70, 70, 70, 70, 10, 100, 10, 10]
/-- Their §5 with a spectator at `60` (`r = 1`), which is index `1` when the opinions are listed
increasingly: the initial opinions. -/
def sbi8_x0 : V 8 := ![0, 60, 71, 100 - Real.goldenRatio, 110, 120 + Real.goldenRatio, 149, 220]
/-- Their §5 with the spectator: the influence bounds. -/
def sbi8_r : V 8 := ![85, 1, 35, 35, 75, 35, 35, 85]

/-! ### Five SBI agents with complex modes; the near-homogeneous SBC family (this development) -/

/-- Five SBI agents: the influence bounds. -/
def sbi5_r : V 5 := ![31, 9, 5, 15, 28]

/-- Five SBI agents: the limit. -/
def sbi5_lim : V 5 := ![0, 10, 18, 20, 42]

/-- Five SBI agents: the averaging map on the offsets of agents `1, 2, 3` under the table
`{0}, {0, 1, 3}, {0, 1, 2, 3, 4}, {0, 2, 3, 4}, {4}` (agents `0` and `4` have offset `0`). -/
def sbi5LinearStep (z : V 3) : V 3 := ![(z 0 + z 2) / 3, (z 0 + z 1 + z 2) / 5, (z 1 + z 2) / 4]

/-- Five SBI agents: the offsets of agents `1, 2, 3` after `t` steps of `sbi5LinearStep` from
`(1/3 − ρ, 1/5, 0)`. -/
def sbi5Offset := sbi5LinearStep^[t] ![1 / 3 - ρ, 1 / 5, 0]

/-- Five SBI agents: the offsets of agents `1, 2, 3` placed between the zero offsets of agents `0`
and `4`. -/
def sbi5Lift (z : V 3) : V 5 := ![0, z 0, z 1, z 2, 0]

/-- Five SBI agents: the initial opinions `(0, 31/3 − ρ, 91/5, 20, 42)`; the construction takes `ρ`
to be the real root of `60ρ³ − 47ρ² + 9ρ − 1`, which lies in `(57/100, 29/50)`. -/
def sbi5_x0 := sbi5_lim + sbi5Lift (sbi5Offset ρ 0)

/-- The five-agent SBC family with parameter `ρ`: the bounds `(6 − 3ρ, 6 + 3ρ, 6 + 3ρ, 6 + 3ρ, 6 − 3ρ)`. -/
def sbc5Family_r : V 5 := ![6 - 3 * ρ, 6 + 3 * ρ, 6 + 3 * ρ, 6 + 3 * ρ, 6 - 3 * ρ]

/-- The five-agent SBC family: the initial opinions `sbc5_lim + ρ sbc5_v`; `ρ = 1` is `sbc5_x0`. -/
def sbc5Family_x0 i := sbc5_lim i + ρ * sbc5_v i

/-! ### Generic theory -/

variable {m r x t} {x₀ L : V n}

-- The data of the explicit systems, unfolded by `simp` (and so by `tt`).
attribute [simp] sbc7_r sbc7_lim sbc7_v sbc7_x0 sbc6_r sbc6_lim sbc6_v sbc6_x0 sbi7_r sbi7_lim sbi_v
  sbi7_x0 sbi7b_r sbi7b_lim sbi7b_x0 sbc5_r sbc5_lim sbc5_v sbc5_x0 sbi6_r sbi6_lim sbi6_v sbi6_x0
  sbc5Family_r sbc5Family_x0 Real.goldenRatio sbc9_r sbc9_x0 sbi8_r sbi8_x0
  sbi5_r sbi5_lim sbi5_x0 sbi5Lift sbi5LinearStep sbi5Offset Real.goldenConj

/-- The trajectory from `x₀`. -/
local notation "ξ" => traj m r x₀

/-- The equi-topology distance is nonnegative and at most half of every gap it is the infimum of. -/
theorem etd_le : j = i ∨ equiTopologyDistance r L i ∈
    Set.Icc 0 (1 / 2 * min |(|L i - L j|) - r i| |(|L i - L j|) - r j|) := by
  apply or_iff_not_imp_left.2
  intro h
  constructor
  apply mul_nonneg one_half_pos.le
  apply Real.sInf_nonneg
  grind
  apply mul_le_mul_of_nonneg_left _ one_half_pos.le
  refine csInf_le ?_ ⟨j, h, min_choice _ _⟩
  use 0
  grind [mem_lowerBounds]

/-- Lemma 4.2: the neighbourhoods are the same throughout an equi-topology neighbourhood. -/
theorem nb_eq (h : EquiTopologyNbhd r L x₀) : neighbors m r x₀ = neighbors m r L := by
  ext i j
  cases m <;>
    grind (splits := 12) [neighbors, Model.bound, h i, h j, @etd_le _ r i j L, @etd_le _ r j i L]

/-- If the matrix at time `t` performs every later step and `x` converges to `L`, then the final value
at constant topology from time `t` is `L`. -/
theorem fv (h : ∀ s ≥ t, adjMatrix m r (x t) *ᵥ x s = x (s + 1)) (hL : x ⟿ L) :
    fvct m r (x t) = L := by
  apply Filter.Tendsto.limUnder_eq
  apply ((Filter.tendsto_add_atTop_iff_nat t).2 hL).congr
  intro k
  induction k <;> grind [pow_succ', mulVec_mulVec, one_mulVec]

/-- `x` starts at `x₀` and is averaged over the neighbourhoods of `x u`, at all times `s`, `u`. -/
local notation "Run" => x₀ = x 0 ∧ ∀ i u, neighbors m r (x u) i ≠ ∅ ∧
  ∀ s, (∑ j, if j ∈ neighbors m r (x u) i then x s j - x (s + 1) i else 0) = 0

/-- Along a `Run`, the matrix at any time `t` performs the step at any time `s`. -/
theorem adj (h : Run) (s t) : adjMatrix m r (x t) *ᵥ x s = x (s + 1) := by
  ext
  simp_all [sub_eq_zero, adjMatrix, mulVec, dotProduct, ← Finset.mul_sum]

/-- A `Run` is the trajectory. -/
theorem run (h : Run) : ξ t = x t := by
  induction t <;> simp_all [traj, Function.iterate_succ_apply', step, adj]

/-- `x` never reaches a fixed state and is never pseudo-stable. -/
notation "O" X => (∀ {τ}, ¬FixedFrom X τ) ∧ ∀ {y τ}, ¬PseudoStableAfter X y τ

/-- If `x` converges and agent `i` changes sides of its limit after every time, then `x` never reaches a
fixed state and is never pseudo-stable. -/
theorem osc (hl : x ⟿ L) (h : ∀ t, ∃ k ≥ t, ¬(x k i < L i ↔ x t i < L i)) : O x := by
  constructor
  all_goals
    intros
    obtain ⟨k⟩ := h ‹_›
    induction k <;>
      grind [Finset.mem_univ i, FixedFrom, PseudoStableAfter, tendsto_nhds_unique hl]

/-- Rational bounds for the square roots in the rates. -/
theorem irr : √2 - 1 ∈ Set.Ioo 0 0.5 ∧ √249 - 15 ∈ Set.Ioo 0 1 ∧ √5 - 1 ∈ Set.Ioo 0 1.3 := by
  norm_num [Real.sqrt_lt', Real.lt_sqrt, sub_lt_iff_lt_add]

/-- Bounds for a power of a rate, alone and times a positive `δ` (and `√2`), for use by `grind`. -/
theorem pw (h : -0.5 ≤ ρ ∧ ρ ≤ 1) : (-0.5 ≤ ρ ^ t ∧ ρ ^ t ≤ 1) ∧
    ∀ δ > 0, ρ ^ t * δ ∈ Set.Icc (-δ) δ ∧ ρ ^ t * δ * √2 ∈ Set.Icc (-2 * δ) (2 * δ) :=
  have a := by induction t <;> constructor <;> norm_num [pow_succ] <;> nlinarith
  ⟨a, fun δ h => by and_intros <;> nlinarith [irr.1.2, mul_pos h irr.1.1]⟩

grind_pattern pw => ρ ^ t where not_value t

/-- Checks a statement about an explicit system: reduce a closed form to `Run`, evaluate the vectors and
split over the agents, then decide each component by linear arithmetic over the powers of the rate. -/
macro "tt" : tactic => `(tactic| (
  try apply run
  simp [↓proximityDigraph, ↓Real.inv_goldenRatio, -inv_pow, neighbors, Model.bound,
    Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.exists_fin_succ, funext_iff, Finset.ext_iff,
    abs_le] at * <;>
    and_intros <;>
    grind (splits := 40) [irr, sbiRate, sbc5Rate, sbi6Rate, Even.pow_pos, Odd.pow_neg]))

/-- A system with closed form `x`, limit `L` and a single mode of rate `ρ < 0`: its limit, final value,
per-step factor, and the absence of fixed states and pseudo-stability. `tt` checks the hypotheses. -/
theorem sys [NeZero n] (hx : ∀ t, ξ t = x t) (L)
    (h : Run ∧ |ρ| < 1 ∧ ρ < 0 ∧ (∀ t, x t 1 ≠ L 1) ∧
      ∀ i t, x (t + 1) i - L i = ρ * (x t i - L i) := by tt) :
    ξ ⟿ L ∧ (∀ {t}, fvct m r (ξ t) = L) ∧
      (∀ {t i} (_ : x t i ≠ L i := by
        revert i
        tt), perStepFactor m r ξ i t = ρ) ∧ O ξ := by
  cases funext hx
  have hd : ξ ⟿ L := tendsto_pi_nhds.2 fun i => tendsto_sub_nhds_zero_iff.1
    (summable_of_ratio_norm_eventually_le h.2.1 (by simp [h.2.2.2.2])).tendsto_atTop_zero
  have hf {t} := fv (fun s _ => adj h.1 s t) hd
  refine ⟨hd, hf, ?_, osc 1 hd fun t => ⟨_, t.le_succ, ?_⟩⟩
  grind [perStepFactor, congrFun hf]
  rw [← sub_neg, h.2.2.2.2, mul_neg_iff]
  grind

-- A trajectory whose table of neighbourhoods is constantly `N`.
variable {N} (hN : ∀ t, neighbors m r (traj m r x₀ t) = N)
include hN

/-- The proximity digraph is constant. -/
theorem dc : Same m r x₀ t x₀ := by
  rw [proximityDigraph, hN, ← hN 0]
  rfl

/-- Without fixed states and pseudo-stability, Conjecture 2.3 and both readings of Theorem 6.4(iv) fail. -/
theorem refute (ho : O ξ) (hr : AllPos r := by tt) :
    ¬Conjecture23ForAgents m n ∧ ¬Theorem64ivForAgents m n ∧ ¬Theorem64ivLiteralForAgents m n := by
  and_intros
  all_goals
    intro h
    have := h r x₀ hr
  grind
  all_goals grind [this 0 fun _ _ => dc hN]

end HK
